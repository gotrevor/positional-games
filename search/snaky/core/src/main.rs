//! snaky-core: compiled VCF + lambda-search prover for the weak polyomino achievement game.
//!
//! A line-for-line mirror of `src/heur.py` (Game, VCF) and `src/lam.py` (Lam), including move
//! ordering and tie-breaks, so both engines visit the same node counts (tests/test_core.py).
//! Output certificates are snaky-cert-v1 and are checked by `checker/check.py`; nothing here
//! is trusted.
//!
//!   snaky-core lam R C --shape x,y;x,y;... [--black i,j,..] [--white i,j,..] [--level L]
//!              [--depth D] [--beam K] [--vcf-depth V] [--vcf-nodes M] [--timeout S] [--out F]
//!
//! Cells are indices i = row*C + col (the Python CLI translates names).

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::io::Write;
use std::time::Instant;

// ---- fast hasher for u128 keys -------------------------------------------------------------
#[derive(Default)]
struct Fx(u64);
impl Hasher for Fx {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = (self.0.rotate_left(5) ^ *b as u64).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
        }
    }
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    fn write_u128(&mut self, i: u128) {
        self.write_u64(i as u64);
        self.write_u64((i >> 64) as u64);
    }
    fn write_u8(&mut self, i: u8) {
        self.write_u64(i as u64);
    }
}
type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<Fx>>;

fn splitmix(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

// ---- board ----------------------------------------------------------------------------------
struct Board {
    r: usize,
    c: usize,
    n: usize,
    k: usize,
    pcells: Vec<Vec<u16>>,
    cell_pl: Vec<Vec<u32>>,
}

fn orientations(shape: &[(i32, i32)]) -> Vec<Vec<(i32, i32)>> {
    let mut out: Vec<Vec<(i32, i32)>> = Vec::new();
    for flip in [false, true] {
        let mut pts: Vec<(i32, i32)> =
            shape.iter().map(|&(x, y)| if flip { (x, -y) } else { (x, y) }).collect();
        for _ in 0..4 {
            pts = pts.iter().map(|&(x, y)| (-y, x)).collect();
            let mx = pts.iter().map(|p| p.0).min().unwrap();
            let my = pts.iter().map(|p| p.1).min().unwrap();
            let mut o: Vec<(i32, i32)> = pts.iter().map(|&(x, y)| (x - mx, y - my)).collect();
            o.sort();
            if !out.contains(&o) {
                out.push(o);
            }
        }
    }
    out
}

impl Board {
    fn new(r: usize, c: usize, shape: &[(i32, i32)]) -> Board {
        let n = r * c;
        let mut pl: Vec<Vec<u16>> = Vec::new();
        for o in orientations(shape) {
            let w = o.iter().map(|p| p.0).max().unwrap() as usize + 1;
            let h = o.iter().map(|p| p.1).max().unwrap() as usize + 1;
            if w > c || h > r {
                continue;
            }
            for dx in 0..=(c - w) {
                for dy in 0..=(r - h) {
                    let mut cells: Vec<u16> =
                        o.iter().map(|&(x, y)| ((y as usize + dy) * c + x as usize + dx) as u16).collect();
                    cells.sort();
                    if !pl.contains(&cells) {
                        pl.push(cells);
                    }
                }
            }
        }
        // Python sorts placements by their integer bitmask: compare highest cell first.
        pl.sort_by(|a, b| {
            let mut ra = a.clone();
            let mut rb = b.clone();
            ra.reverse();
            rb.reverse();
            ra.cmp(&rb)
        });
        let mut cell_pl = vec![Vec::new(); n];
        for (j, p) in pl.iter().enumerate() {
            for &x in p {
                cell_pl[x as usize].push(j as u32);
            }
        }
        Board { r, c, n, k: shape.len(), pcells: pl, cell_pl }
    }

    fn name(&self, i: usize) -> String {
        format!("{}{}", (b'a' + (i % self.c) as u8) as char, i / self.c + 1)
    }
}

// ---- indexed set (O(1) add/remove, unordered) -----------------------------------------------
struct ISet {
    items: Vec<u32>,
    pos: Vec<u32>, // u32::MAX = absent
}
impl ISet {
    fn new(n: usize) -> ISet {
        ISet { items: Vec::new(), pos: vec![u32::MAX; n] }
    }
    fn add(&mut self, j: u32) {
        if self.pos[j as usize] == u32::MAX {
            self.pos[j as usize] = self.items.len() as u32;
            self.items.push(j);
        }
    }
    fn discard(&mut self, j: u32) {
        let p = self.pos[j as usize];
        if p != u32::MAX {
            let last = *self.items.last().unwrap();
            self.items[p as usize] = last;
            self.pos[last as usize] = p;
            self.items.pop();
            self.pos[j as usize] = u32::MAX;
        }
    }
}

// ---- game -----------------------------------------------------------------------------------
struct Game<'a> {
    bd: &'a Board,
    color: Vec<u8>,
    bcnt: Vec<u8>,
    wcnt: Vec<u8>,
    fives: ISet,
    fours: ISet,
    hist: Vec<(u16, u8)>,
    zb: Vec<u128>,
    zw: Vec<u128>,
    key: u128,
}

impl<'a> Game<'a> {
    fn new(bd: &'a Board) -> Game<'a> {
        let p = bd.pcells.len();
        let mut s = 0x5eed_u64;
        let mut z = || ((splitmix(&mut s) as u128) << 64) | splitmix(&mut s) as u128;
        let zb: Vec<u128> = (0..bd.n).map(|_| z()).collect();
        let zw: Vec<u128> = (0..bd.n).map(|_| z()).collect();
        Game {
            bd,
            color: vec![0; bd.n],
            bcnt: vec![0; p],
            wcnt: vec![0; p],
            fives: ISet::new(p),
            fours: ISet::new(p),
            hist: Vec::new(),
            zb,
            zw,
            key: 0,
        }
    }

    fn play(&mut self, c: usize, who: u8) {
        debug_assert!(self.color[c] == 0);
        self.color[c] = who;
        self.hist.push((c as u16, who));
        let k = self.bd.k as u8;
        if who == 1 {
            self.key ^= self.zb[c];
            for &j in &self.bd.cell_pl[c] {
                let ju = j as usize;
                self.bcnt[ju] += 1;
                let b = self.bcnt[ju];
                if self.wcnt[ju] == 0 {
                    if b + 2 == k {
                        self.fours.add(j);
                    } else if b + 1 == k {
                        self.fours.discard(j);
                        self.fives.add(j);
                    } else if b == k {
                        self.fives.discard(j);
                    }
                }
            }
        } else {
            self.key ^= self.zw[c];
            for &j in &self.bd.cell_pl[c] {
                self.wcnt[j as usize] += 1;
                self.fives.discard(j);
                self.fours.discard(j);
            }
        }
    }

    fn undo(&mut self) {
        let (c, who) = self.hist.pop().unwrap();
        let c = c as usize;
        self.color[c] = 0;
        let k = self.bd.k as u8;
        if who == 1 {
            self.key ^= self.zb[c];
            for &j in &self.bd.cell_pl[c] {
                let ju = j as usize;
                self.bcnt[ju] -= 1;
                let b = self.bcnt[ju];
                if self.wcnt[ju] == 0 {
                    if b + 1 == k {
                        self.fives.add(j);
                    } else if b + 2 == k {
                        self.fives.discard(j);
                        self.fours.add(j);
                    } else if b + 3 == k {
                        self.fours.discard(j);
                    }
                }
            }
        } else {
            self.key ^= self.zw[c];
            for &j in &self.bd.cell_pl[c] {
                let ju = j as usize;
                self.wcnt[ju] -= 1;
                if self.wcnt[ju] == 0 {
                    if self.bcnt[ju] as usize + 1 == self.bd.k {
                        self.fives.add(j);
                    } else if self.bcnt[ju] as usize + 2 == self.bd.k {
                        self.fours.add(j);
                    }
                }
            }
        }
    }

    fn missing(&self, j: usize) -> usize {
        for &c in &self.bd.pcells[j] {
            if self.color[c as usize] == 0 {
                return c as usize;
            }
        }
        panic!("five with no free cell")
    }

    /// Python's threats(): fives in ascending j, first five seen per threat cell, in order.
    fn threats(&self, out: &mut Vec<(usize, usize)>) {
        out.clear();
        let mut js: Vec<u32> = self.fives.items.clone();
        js.sort_unstable();
        for j in js {
            let t = self.missing(j as usize);
            if !out.iter().any(|&(c, _)| c == t) {
                out.push((t, j as usize));
            }
        }
    }

    fn eval_cells(&self, base: f64) -> Vec<f64> {
        let mut pw = [0f64; 16];
        for i in 0..=self.bd.k {
            pw[i] = base.powi(i as i32);
        }
        let mut sc = vec![0f64; self.bd.n];
        for j in 0..self.bd.pcells.len() {
            if self.wcnt[j] != 0 {
                continue;
            }
            let v = pw[self.bcnt[j] as usize];
            for &c in &self.bd.pcells[j] {
                sc[c as usize] += v;
            }
        }
        for c in 0..self.bd.n {
            if self.color[c] != 0 {
                sc[c] = 0.0;
            }
        }
        sc
    }

    fn four_cells(&self) -> Vec<usize> {
        let mut out: Vec<usize> = Vec::new();
        for &j in &self.fours.items {
            for &c in &self.bd.pcells[j as usize] {
                if self.color[c as usize] == 0 {
                    out.push(c as usize);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

// ---- proofs ---------------------------------------------------------------------------------
#[derive(Clone, Debug)]
enum Item {
    Win { c: usize, j: usize },
    Five { c: usize, t: usize, j: usize },
    Double { c: usize, t1: usize, j1: usize, t2: usize, j2: usize },
}

enum Proof {
    Vcf(Vec<Item>),
    Move { c: usize, zone: Vec<usize>, replies: Vec<(usize, u32)>, pass: u32 },
}

// ---- VCF ------------------------------------------------------------------------------------
struct Vcf {
    fail: FxMap<u128, i32>,
    nodes: u64,
    max_nodes: u64,
    thr: Vec<(usize, usize)>,
}

impl Vcf {
    fn solve(&mut self, g: &mut Game, depth: i32) -> Option<Vec<Item>> {
        self.fail.clear();
        self.nodes = 0;
        g.threats(&mut self.thr);
        if let Some(&(t, j)) = self.thr.first() {
            return Some(vec![Item::Win { c: t, j }]);
        }
        self.rec(g, depth)
    }

    fn rec(&mut self, g: &mut Game, depth: i32) -> Option<Vec<Item>> {
        if depth <= 0 || self.nodes >= self.max_nodes {
            return None;
        }
        if let Some(&d) = self.fail.get(&g.key) {
            if d >= depth {
                return None;
            }
        }
        self.nodes += 1;
        let cands = g.four_cells();
        let mut scored: Vec<(i64, usize, Vec<(usize, usize)>)> = Vec::with_capacity(cands.len());
        for c in cands {
            g.play(c, 1);
            g.threats(&mut self.thr);
            g.undo();
            scored.push((-(self.thr.len() as i64), c, self.thr.clone()));
        }
        scored.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
        for (_, c, thr) in &scored {
            if thr.len() >= 2 {
                let mut s = thr.clone();
                s.sort();
                return Some(vec![Item::Double { c: *c, t1: s[0].0, j1: s[0].1, t2: s[1].0, j2: s[1].1 }]);
            }
        }
        for (_, c, thr) in &scored {
            if thr.len() != 1 {
                continue;
            }
            let (t, j) = thr[0];
            g.play(*c, 1);
            g.play(t, 2);
            let sub = self.rec(g, depth - 1);
            g.undo();
            g.undo();
            if let Some(mut s) = sub {
                let mut v = vec![Item::Five { c: *c, t, j }];
                v.append(&mut s);
                return Some(v);
            }
        }
        self.fail.insert(g.key, depth);
        None
    }
}

// ---- lambda search --------------------------------------------------------------------------
struct Lam {
    vcf_depth: i32,
    beam: usize,
    deadline: Instant,
    timed_out: bool,
    vcf: Vcf,
    fail: FailTable,        // key = 64-bit mix of (position, level); a collision costs only completeness
    pass_min: usize,
    reuse: bool,
    killer: bool,
    hint: Option<usize>,
    n_reused: u64,
    ok: FxMap<u128, (i32, i32, u32)>,
    proofs: Vec<Proof>,
    supp_memo: Vec<Option<Vec<u16>>>,
    n_provb: u64,
    n_vcf: u64,
}

impl Lam {
    fn add(&mut self, p: Proof) -> u32 {
        self.proofs.push(p);
        self.supp_memo.push(None);
        (self.proofs.len() - 1) as u32
    }

    fn vcf_support(bd: &Board, line: &[Item], s: &mut Vec<u16>) {
        for it in line {
            match *it {
                Item::Five { c, t, j } => {
                    s.push(c as u16);
                    s.push(t as u16);
                    s.extend_from_slice(&bd.pcells[j]);
                }
                Item::Win { c, j } => {
                    s.push(c as u16);
                    s.extend_from_slice(&bd.pcells[j]);
                }
                Item::Double { c, t1, j1, t2, j2 } => {
                    s.push(c as u16);
                    s.push(t1 as u16);
                    s.push(t2 as u16);
                    s.extend_from_slice(&bd.pcells[j1]);
                    s.extend_from_slice(&bd.pcells[j2]);
                }
            }
        }
    }

    /// Sorted, deduplicated support of proof p (checker/check.py's supp).
    fn supp(&mut self, bd: &Board, p: u32) -> Vec<u16> {
        if let Some(s) = &self.supp_memo[p as usize] {
            return s.clone();
        }
        let mut s: Vec<u16> = Vec::new();
        let (subs, pass): (Vec<u32>, Option<u32>) = match &self.proofs[p as usize] {
            Proof::Vcf(line) => {
                Lam::vcf_support(bd, line, &mut s);
                (vec![], None)
            }
            Proof::Move { c, zone, replies, pass } => {
                s.push(*c as u16);
                s.extend(zone.iter().map(|&z| z as u16));
                (replies.iter().map(|r| r.1).collect(), Some(*pass))
            }
        };
        if let Some(pp) = pass {
            let x = self.supp(bd, pp);
            s.extend(x);
        }
        for q in subs {
            let x = self.supp(bd, q);
            s.extend(x);
        }
        s.sort_unstable();
        s.dedup();
        self.supp_memo[p as usize] = Some(s.clone());
        s
    }

    fn solve(&mut self, g: &mut Game, n: i32, depth: i32) -> Option<u32> {
        let r = self.prov_b(g, n, depth, false);
        if self.timed_out {
            None
        } else {
            r
        }
    }

    /// `want_min`: this call computes a pass child, whose support becomes the parent's White
    /// zone; with --pass-min M > 0, collect up to M successful threats and keep the proof with
    /// the smallest support.  M = 0 (default) is the Python-identical search.
    fn prov_b(&mut self, g: &mut Game, n: i32, depth: i32, want_min: bool) -> Option<u32> {
        if self.timed_out {
            return None;
        }
        if (self.n_provb & 255) == 0 && Instant::now() > self.deadline {
            self.timed_out = true;
            return None;
        }
        if let Some(&(hn, hd, hp)) = self.ok.get(&g.key) {
            if hn <= n && hd <= depth {
                return Some(hp);
            }
        }
        let fk = fail_key(g.key, n);
        if let Some(d) = self.fail.get(fk) {
            if d >= depth {
                return None;
            }
        }
        self.n_provb += 1;
        let r = self.prov_b_inner(g, n, depth, want_min);
        if self.timed_out {
            return None;
        }
        match r {
            None => {
                self.fail.insert(fk, depth);
            }
            Some(p) => {
                self.ok.insert(g.key, (n, depth, p));
            }
        }
        r
    }

    fn prov_b_inner(&mut self, g: &mut Game, n: i32, depth: i32, want_min: bool) -> Option<u32> {
        let hint_top = self.hint.take();
        self.hint = None;
        self.n_vcf += 1;
        if let Some(line) = self.vcf.solve(g, self.vcf_depth) {
            return Some(self.add(Proof::Vcf(line)));
        }
        if n <= 0 || depth <= 0 {
            return None;
        }
        let hint = hint_top;
        let ev = g.eval_cells(8.0);
        let mut cands: Vec<usize> = (0..g.bd.n).filter(|&c| g.color[c] == 0 && ev[c] > 0.0).collect();
        cands.sort_by(|&a, &b| ev[b].partial_cmp(&ev[a]).unwrap().then(a.cmp(&b)));
        if let Some(h) = hint {
            if let Some(i) = cands.iter().position(|&c| c == h) {
                let c = cands.remove(i);
                cands.insert(0, c);
            }
        }
        let collect = if want_min { self.pass_min } else { 0 };
        let mut best: Option<(usize, u32)> = None;
        let mut found = 0;
        let mut tried = 0;
        for c in cands {
            if tried >= self.beam {
                break;
            }
            g.play(c, 1);
            let pp = self.prov_b(g, n - 1, depth - 1, true);
            if self.timed_out {
                g.undo();
                return None;
            }
            let pp = match pp {
                None => {
                    g.undo();
                    continue;
                }
                Some(p) => p,
            };
            tried += 1;
            let r = self.prov_w(g, n, depth, pp);
            g.undo();
            if self.timed_out {
                return None;
            }
            if let Some((zone, replies)) = r {
                let p = self.add(Proof::Move { c, zone, replies, pass: pp });
                if collect == 0 {
                    return Some(p);
                }
                let sz = self.supp(g.bd, p).len();
                if best.map_or(true, |(b, _)| sz < b) {
                    best = Some((sz, p));
                }
                found += 1;
                if found >= collect {
                    break;
                }
            }
        }
        best.map(|(_, p)| p)
    }

    fn prov_w(&mut self, g: &mut Game, n: i32, depth: i32, pp: u32) -> Option<(Vec<usize>, Vec<(usize, u32)>)> {
        let bd = g.bd;
        let zone: Vec<usize> =
            self.supp(bd, pp).into_iter().map(|c| c as usize).filter(|&c| g.color[c] == 0).collect();
        let hsp = g.eval_cells(16.0);
        let mut order = zone.clone();
        order.sort_by(|&a, &b| hsp[b].partial_cmp(&hsp[a]).unwrap().then(a.cmp(&b)));
        let mut replies = Vec::with_capacity(order.len());
        // --reuse: a proof P found after White reply w1 never mentions w1, so it is valid with
        // w1 deleted, hence also after any other reply w2 outside supp(P) (rule R5).
        let mut found: Vec<(u32, Vec<u16>)> = Vec::new();
        for w in order {
            if self.reuse {
                if let Some((p, _)) = found.iter().find(|(_, s)| s.binary_search(&(w as u16)).is_err()) {
                    replies.push((w, *p));
                    self.n_reused += 1;
                    continue;
                }
            }
            g.play(w, 2);
            if self.killer {
                self.hint = found.last().and_then(|(p, _)| match &self.proofs[*p as usize] {
                    Proof::Move { c, .. } => Some(*c),
                    Proof::Vcf(_) => None,
                });
            }
            let r = self.prov_b(g, n, depth - 1, false);
            self.hint = None;
            g.undo();
            match r {
                None => return None,
                Some(p) => {
                    replies.push((w, p));
                    if self.reuse || self.killer {
                        let s = self.supp(bd, p);
                        found.push((p, s));
                    }
                }
            }
        }
        Some((zone, replies))
    }
}

fn fail_key(key: u128, n: i32) -> u64 {
    ((key as u64) ^ ((key >> 64) as u64).rotate_left(17)).wrapping_add((n as u64).wrapping_mul(0x9e3779b97f4a7c15))
}

/// Fixed-size 4-way replacement table for failed (position, level) -> depth.  Lossy by design:
/// a dropped or (56-bit) mismatched entry only costs re-search or completeness, never soundness.
/// Entry = (key >> 8) << 8 | (depth + 1); 0 = empty.
struct RTable {
    slots: Vec<u64>,
    mask: usize,
    used: usize,
    replaced: u64,
}
impl RTable {
    fn new(bits: u32) -> RTable {
        RTable { slots: vec![0; 1usize << bits], mask: (1usize << bits) - 1, used: 0, replaced: 0 }
    }
    fn get(&self, key: u64) -> Option<i32> {
        let b = (key as usize) & self.mask & !3;
        let tag = key >> 8;
        for i in 0..4 {
            let e = self.slots[b + i];
            if e != 0 && e >> 8 == tag {
                return Some((e & 255) as i32 - 1);
            }
        }
        None
    }
    fn insert(&mut self, key: u64, depth: i32) {
        let b = (key as usize) & self.mask & !3;
        let tag = key >> 8;
        let e_new = (tag << 8) | (depth as u64 + 1);
        let mut victim = b;
        let mut vd = u64::MAX;
        for i in 0..4 {
            let e = self.slots[b + i];
            if e == 0 || e >> 8 == tag {
                if e == 0 {
                    self.used += 1;
                }
                self.slots[b + i] = e_new;
                return;
            }
            if (e & 255) < vd {
                vd = e & 255;
                victim = b + i;
            }
        }
        self.replaced += 1;
        self.slots[victim] = e_new;
    }
}

enum FailTable {
    Exact(FxMap<u64, i8>, usize, u64), // map, cap, clears
    Repl(RTable),
}
impl FailTable {
    fn get(&self, k: u64) -> Option<i32> {
        match self {
            FailTable::Exact(m, _, _) => m.get(&k).map(|&d| d as i32),
            FailTable::Repl(t) => t.get(k),
        }
    }
    fn insert(&mut self, k: u64, d: i32) {
        match self {
            FailTable::Exact(m, cap, clears) => {
                if m.len() >= *cap {
                    m.clear();
                    *clears += 1;
                }
                m.insert(k, d as i8);
            }
            FailTable::Repl(t) => t.insert(k, d),
        }
    }
    fn describe(&self) -> String {
        match self {
            FailTable::Exact(m, _, c) => format!("fail={} clears={}", m.len(), c),
            FailTable::Repl(t) => format!("fail={} replaced={}", t.used, t.replaced),
        }
    }
}

// ---- certificate emission (mirrors Lam.cert / emit_vcf) -------------------------------------
struct Emitter {
    nodes: Vec<String>,
    memo: FxMap<(u32, u128), usize>,
}

impl Emitter {
    fn add(&mut self, s: String) -> usize {
        self.nodes.push(s);
        self.nodes.len() - 1
    }
    fn cells(v: &[u16]) -> String {
        let s: Vec<String> = v.iter().map(|x| x.to_string()).collect();
        format!("[{}]", s.join(","))
    }
    fn won(&mut self, bd: &Board, j: usize) -> usize {
        let s = format!("{{\"won\":{}}}", Emitter::cells(&bd.pcells[j]));
        self.add(s)
    }
    fn play(&mut self, b: usize, next: usize) -> usize {
        self.add(format!("{{\"play\":{},\"next\":{}}}", b, next))
    }
    fn zone(&mut self, zone: &[usize], replies: &[(usize, usize)], pass: usize) -> usize {
        let z: Vec<String> = zone.iter().map(|x| x.to_string()).collect();
        let r: Vec<String> = replies.iter().map(|(w, c)| format!("[{},{}]", w, c)).collect();
        self.add(format!("{{\"zone\":[{}],\"replies\":[{}],\"pass\":{}}}", z.join(","), r.join(","), pass))
    }
    fn vcf(&mut self, bd: &Board, line: &[Item], i: usize) -> usize {
        match line[i] {
            Item::Win { c, j } => {
                let w = self.won(bd, j);
                self.play(c, w)
            }
            Item::Double { c, t1, j1, t2, j2 } => {
                let w1 = self.won(bd, j1);
                let pass_n = self.play(t1, w1);
                let w2 = self.won(bd, j2);
                let after = self.play(t2, w2);
                let wn = self.zone(&[t1], &[(t1, after)], pass_n);
                self.play(c, wn)
            }
            Item::Five { c, t, j } => {
                let w = self.won(bd, j);
                let pass_n = self.play(t, w);
                let child = self.vcf(bd, line, i + 1);
                let wn = self.zone(&[t], &[(t, child)], pass_n);
                self.play(c, wn)
            }
        }
    }
    fn emit(&mut self, lam: &Lam, g: &mut Game, p: u32) -> usize {
        // Node JSON never depends on the position, so with --reuse (a proof answering several
        // positions) one copy per proof suffices; otherwise mirror Python's per-position memo.
        let mk = if lam.reuse { (p, 0) } else { (p, g.key) };
        if let Some(&r) = self.memo.get(&mk) {
            return r;
        }
        let r = match &lam.proofs[p as usize] {
            Proof::Vcf(line) => self.vcf(g.bd, line, 0),
            Proof::Move { c, zone, replies, pass } => {
                g.play(*c, 1);
                let pass_id = self.emit(lam, g, *pass);
                let mut rs = Vec::with_capacity(replies.len());
                for &(w, sub) in replies {
                    g.play(w, 2);
                    rs.push((w, self.emit(lam, g, sub)));
                    g.undo();
                }
                g.undo();
                let wn = self.zone(zone, &rs, pass_id);
                self.play(*c, wn)
            }
        };
        self.memo.insert(mk, r);
        r
    }
}

// ---- CLI ------------------------------------------------------------------------------------
fn parse_list(s: &str) -> Vec<usize> {
    s.split(',').filter(|x| !x.is_empty()).map(|x| x.trim().parse().expect("cell index")).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 4 || args[1] != "lam" {
        eprintln!("usage: snaky-core lam R C --shape x,y;... [--black ..] [--white ..] [--level L] \
                   [--depth D] [--beam K] [--vcf-depth V] [--vcf-nodes M] [--timeout S] [--out F]");
        std::process::exit(2);
    }
    let r: usize = args[2].parse().unwrap();
    let c: usize = args[3].parse().unwrap();
    let mut shape: Vec<(i32, i32)> = vec![(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)];
    let (mut black, mut white) = (Vec::new(), Vec::new());
    let (mut level, mut depth, mut beam, mut vcf_depth, mut vcf_nodes) = (2i32, 4i32, 8usize, 10i32, 20000u64);
    let mut timeout = 570f64;
    let mut fail_cap: usize = 100_000_000;
    let mut tt_bits: u32 = 0;
    let mut pass_min: usize = 0;
    let mut reuse = false;
    let mut killer = false;
    let mut out: Option<String> = None;
    let mut i = 4;
    while i < args.len() {
        let v = args.get(i + 1).cloned().unwrap_or_default();
        match args[i].as_str() {
            "--shape" => {
                shape = v
                    .split(';')
                    .map(|p| {
                        let xy: Vec<i32> = p.split(',').map(|x| x.parse().unwrap()).collect();
                        (xy[0], xy[1])
                    })
                    .collect()
            }
            "--black" => black = parse_list(&v),
            "--white" => white = parse_list(&v),
            "--level" => level = v.parse().unwrap(),
            "--depth" => depth = v.parse().unwrap(),
            "--beam" => beam = v.parse().unwrap(),
            "--vcf-depth" => vcf_depth = v.parse().unwrap(),
            "--vcf-nodes" => vcf_nodes = v.parse().unwrap(),
            "--timeout" => timeout = v.parse().unwrap(),
            "--out" => out = Some(v),
            "--fail-cap" => fail_cap = v.parse().unwrap(),
            "--tt-bits" => tt_bits = v.parse().unwrap(),
            "--pass-min" => pass_min = v.parse().unwrap(),
            "--reuse" => reuse = v == "1",
            "--killer" => killer = v == "1",
            x => panic!("unknown option {}", x),
        }
        i += 2;
    }
    let bd = Board::new(r, c, &shape);
    let mut g = Game::new(&bd);
    for &x in &black {
        g.play(x, 1);
    }
    for &x in &white {
        g.play(x, 2);
    }
    let t0 = Instant::now();
    let mut lam = Lam {
        vcf_depth,
        beam,
        deadline: t0 + std::time::Duration::from_secs_f64(timeout),
        timed_out: false,
        vcf: Vcf { fail: FxMap::default(), nodes: 0, max_nodes: vcf_nodes, thr: Vec::new() },
        fail: if tt_bits == 0 {
            FailTable::Exact(FxMap::default(), fail_cap, 0)
        } else {
            FailTable::Repl(RTable::new(tt_bits))
        },
        pass_min,
        reuse,
        killer,
        hint: None,
        n_reused: 0,
        ok: FxMap::default(),
        proofs: Vec::new(),
        supp_memo: Vec::new(),
        n_provb: 0,
        n_vcf: 0,
    };
    let mut res: Option<(i32, i32, u32)> = None;
    for d in 0..=depth {
        for n in 0..=level.min(d) {
            if let Some(p) = lam.solve(&mut g, n, d) {
                res = Some((n, d, p));
                break;
            }
        }
        eprintln!(
            "depth {}: {} ({:.1}s, {} nodes) [tt {} ok={} proofs={} reused={}]",
            d,
            if res.is_some() { "PROVED" } else { "no proof" },
            t0.elapsed().as_secs_f64(),
            lam.n_provb,
            lam.fail.describe(),
            lam.ok.len(),
            lam.proofs.len(),
            lam.n_reused
        );
        if res.is_some() || lam.timed_out {
            break;
        }
    }
    let el = t0.elapsed().as_secs_f64();
    match res {
        None => {
            println!(
                "NO PROOF level<={} depth<={} {:.1}s nodes={}{}",
                level,
                depth,
                el,
                lam.n_provb,
                if lam.timed_out { " TIMEOUT" } else { "" }
            );
            std::process::exit(1);
        }
        Some((n, d, p)) => {
            let mut em = Emitter { nodes: Vec::new(), memo: FxMap::default() };
            let root = em.emit(&lam, &mut g, p);
            let s = lam.supp(&bd, p);
            let rows: Vec<usize> = s.iter().map(|&x| x as usize / bd.c).collect();
            let cols: Vec<usize> = s.iter().map(|&x| x as usize % bd.c).collect();
            if let Some(path) = out {
                let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
                let sh: Vec<String> = shape.iter().map(|(x, y)| format!("[{},{}]", x, y)).collect();
                let bl: Vec<String> = black.iter().map(|x| x.to_string()).collect();
                let wh: Vec<String> = white.iter().map(|x| x.to_string()).collect();
                write!(
                    f,
                    "{{\"format\":\"snaky-cert-v1\",\"claim\":\"black\",\"rows\":{},\"cols\":{},\"shape\":[{}],\
                     \"black\":[{}],\"white\":[{}],\"root\":{},\"nodes\":[",
                    bd.r,
                    bd.c,
                    sh.join(","),
                    bl.join(","),
                    wh.join(","),
                    root
                )
                .unwrap();
                for (k, nd) in em.nodes.iter().enumerate() {
                    if k > 0 {
                        f.write_all(b",").unwrap();
                    }
                    f.write_all(nd.as_bytes()).unwrap();
                }
                f.write_all(b"]}").unwrap();
            }
            let first = match &lam.proofs[p as usize] {
                Proof::Move { c, .. } => bd.name(*c),
                Proof::Vcf(_) => "vcf".to_string(),
            };
            println!(
                "BLACK WINS level={} depth={} nodes={} bbox={}x{} first={} {:.1}s searched={}",
                n,
                d,
                em.nodes.len(),
                rows.iter().max().unwrap() - rows.iter().min().unwrap() + 1,
                cols.iter().max().unwrap() - cols.iter().min().unwrap() + 1,
                first,
                el,
                lam.n_provb
            );
        }
    }
}
