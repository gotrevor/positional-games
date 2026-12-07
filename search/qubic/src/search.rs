//! Proof search: does X (first player) win from a given position?
//!
//! Two layers, as in Allis (1994) ch. 4:
//! - `vcf`: a sound continuous-threat search.  Every attacker move makes a threat, so every
//!   defender reply is forced; a double threat (with no defender immediate win) wins.
//! - `mid`: depth-first proof-number search (df-pn) over canonical positions, with `eval`
//!   (immediate wins, forced blocks, VCF for either side) at each new node.
//!
//! X nodes are OR nodes, O nodes are AND nodes.  "Disproved" means X has no forced win
//! (O wins or draws); every move is generated at every node, so disproofs are sound too.

use crate::board::{o_pairing_holds, threat_makers, threats, N};
use crate::sym::canonical;
use rustc_hash::FxHashMap;

pub const INF: u64 = 1 << 50;
const FULL: u64 = u64::MAX;
const VCF_CACHE_BITS: u32 = 22;
const LEAF_CACHE_BITS: u32 = 22;
/// df-pn "1+epsilon" threshold widening, to cut re-expansion thrash.
const EPS: f64 = 0.25;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Value {
    XWin,
    NotXWin,
}

pub fn x_to_move(x: u64, o: u64) -> bool {
    x.count_ones() == o.count_ones()
}

pub struct Solver {
    /// Expanded nodes only.  Unexpanded leaves live in the lossy `leaf_cache`: their values are
    /// recomputable by `eval`, so evicting one costs time, never soundness.
    pub tt: FxHashMap<(u64, u64), (u64, u64)>,
    vcf_cache: Vec<(u64, u64, bool)>,
    leaf_cache: Vec<(u64, u64, u64, u64)>,
    pub nodes: u64,
    pub max_tt: usize,
}

impl Solver {
    pub fn new(max_tt: usize) -> Self {
        Solver {
            tt: FxHashMap::default(),
            vcf_cache: vec![(u64::MAX, u64::MAX, false); 1 << VCF_CACHE_BITS],
            leaf_cache: vec![(u64::MAX, u64::MAX, 0, 0); 1 << LEAF_CACHE_BITS],
            nodes: 0,
            max_tt,
        }
    }

    /// Attacker `a` to move; true iff `a` wins by a continuous sequence of threats.
    pub fn vcf(&mut self, a: u64, d: u64) -> bool {
        self.vcf_move(a, d).is_some()
    }

    /// The first move of a continuous-threat win for `a` (to move), if one exists.
    pub fn vcf_move(&mut self, a: u64, d: u64) -> Option<u8> {
        let win = threats(a, d);
        if win != 0 {
            return Some(win.trailing_zeros() as u8);
        }
        let h = (a.wrapping_mul(0x9E3779B97F4A7C15) ^ d.wrapping_mul(0xC2B2AE3D27D4EB4F))
            >> (64 - VCF_CACHE_BITS);
        let slot = self.vcf_cache[h as usize];
        if slot.0 == a && slot.1 == d && !slot.2 {
            return None;
        }
        let dt = threats(d, a);
        if dt.count_ones() >= 2 {
            self.vcf_cache[h as usize] = (a, d, false);
            return None;
        }
        let mut cands = if dt != 0 { dt } else { threat_makers(a, d) };
        while cands != 0 {
            let m = cands.trailing_zeros();
            cands &= cands - 1;
            let a2 = a | 1u64 << m;
            let t = threats(a2, d);
            if t == 0 {
                continue;
            }
            if t.count_ones() >= 2 {
                return Some(m as u8);
            }
            if self.vcf_inner(a2, d | t) {
                return Some(m as u8);
            }
        }
        self.vcf_cache[h as usize] = (a, d, false);
        None
    }

    fn vcf_inner(&mut self, a: u64, d: u64) -> bool {
        self.vcf_move(a, d).is_some()
    }

    /// Static value of a position, if decided without branching search.
    pub fn eval(&mut self, x: u64, o: u64) -> Option<Value> {
        if x_to_move(x, o) {
            if threats(x, o) != 0 {
                return Some(Value::XWin);
            }
            if threats(o, x).count_ones() >= 2 {
                return Some(Value::NotXWin);
            }
            if self.vcf(x, o) {
                return Some(Value::XWin);
            }
            if o_pairing_holds(x, o) {
                return Some(Value::NotXWin);
            }
            if x | o == FULL {
                return Some(Value::NotXWin);
            }
        } else {
            if threats(o, x) != 0 {
                return Some(Value::NotXWin);
            }
            if threats(x, o).count_ones() >= 2 {
                return Some(Value::XWin);
            }
            if self.vcf(o, x) {
                return Some(Value::NotXWin);
            }
            // One O stone kills at most 7 lines, so skip the scan when pairing is out of reach.
            let live = crate::board::lines().iter().filter(|&&l| l & o == 0).count() as u32;
            let empty = (!(x | o)).count_ones();
            if 2 * live.saturating_sub(7) <= empty - 1 {
                let mut ms = Self::moves(x, o);
                while ms != 0 {
                    let m = 1u64 << ms.trailing_zeros();
                    ms &= ms - 1;
                    if o_pairing_holds(x, o | m) {
                        return Some(Value::NotXWin);
                    }
                }
            }
        }
        None
    }

    /// Legal moves, narrowed to the single forced block when the opponent threatens.
    pub fn moves(x: u64, o: u64) -> u64 {
        let empty = !(x | o);
        let opp_threat = if x_to_move(x, o) { threats(o, x) } else { threats(x, o) };
        if opp_threat != 0 { opp_threat & empty } else { empty }
    }

    pub fn children(x: u64, o: u64) -> Vec<(u64, u64)> {
        let xm = x_to_move(x, o);
        let mut ms = Self::moves(x, o);
        let mut out = Vec::with_capacity(ms.count_ones() as usize);
        while ms != 0 {
            let m = 1u64 << ms.trailing_zeros();
            ms &= ms - 1;
            let c = if xm { canonical(x | m, o) } else { canonical(x, o | m) };
            out.push(c);
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    fn lookup(&mut self, k: (u64, u64)) -> (u64, u64) {
        if let Some(&v) = self.tt.get(&k) {
            return v;
        }
        let h = ((k.0.wrapping_mul(0x9E3779B97F4A7C15) ^ k.1.wrapping_mul(0xD6E8FEB86659FD93))
            >> (64 - LEAF_CACHE_BITS)) as usize;
        let e = self.leaf_cache[h];
        if e.0 == k.0 && e.1 == k.1 {
            return (e.2, e.3);
        }
        let v = match self.eval(k.0, k.1) {
            Some(Value::XWin) => (0, INF),
            Some(Value::NotXWin) => (INF, 0),
            None => {
                let n = Self::moves(k.0, k.1).count_ones() as u64;
                if x_to_move(k.0, k.1) { (1, n) } else { (n, 1) }
            }
        };
        self.leaf_cache[h] = (k.0, k.1, v.0, v.1);
        v
    }

    /// Solve a canonical position; returns (pn, dn) — (0, INF) proved, (INF, 0) disproved.
    pub fn solve(&mut self, k: (u64, u64)) -> (u64, u64) {
        self.mid(k, INF, INF)
    }

    fn mid(&mut self, k: (u64, u64), thpn: u64, thdn: u64) -> (u64, u64) {
        let (pn, dn) = self.lookup(k);
        if pn == 0 || dn == 0 || pn >= thpn || dn >= thdn {
            return (pn, dn);
        }
        if self.tt.len() > self.max_tt {
            return (pn, dn);
        }
        self.nodes += 1;
        let or = x_to_move(k.0, k.1);
        let kids = Self::children(k.0, k.1);
        loop {
            // For OR nodes "a" = pn (min) and "b" = dn (sum); AND nodes swap the roles.
            let mut amin = INF;
            let mut amin2 = INF;
            let mut bsum = 0u64;
            let mut best = 0usize;
            let mut best_b = 0u64;
            for (i, &c) in kids.iter().enumerate() {
                let (cp, cd) = self.lookup(c);
                let (a, b) = if or { (cp, cd) } else { (cd, cp) };
                bsum = (bsum + b).min(INF);
                if a < amin {
                    amin2 = amin;
                    amin = a;
                    best = i;
                    best_b = b;
                } else if a < amin2 {
                    amin2 = a;
                }
            }
            let (npn, ndn) = if or { (amin, bsum) } else { (bsum, amin) };
            self.tt.insert(k, (npn, ndn));
            if npn >= thpn || ndn >= thdn || npn == 0 || ndn == 0 || self.tt.len() > self.max_tt {
                return (npn, ndn);
            }
            let (tha, thb) = if or { (thpn, thdn) } else { (thdn, thpn) };
            let widened = if amin2 >= INF { INF } else { ((amin2 as f64) * (1.0 + EPS)).ceil() as u64 + 1 };
            let child_a = tha.min(widened).min(INF);
            let child_b = (thb.saturating_sub(bsum)).saturating_add(best_b).min(INF);
            let (cpn, cdn) = if or { (child_a, child_b) } else { (child_b, child_a) };
            self.mid(kids[best], cpn, cdn);
        }
    }

    /// After a successful `solve`, write X's strategy as a dictionary: one line per canonical
    /// X-to-move position reachable against every O reply, `x_hex o_hex move`.  Positions where
    /// X already has an immediate win are omitted (a checker finds those itself).
    pub fn export(&mut self, root: (u64, u64), out: &mut impl std::io::Write) -> std::io::Result<usize> {
        let mut seen: rustc_hash::FxHashSet<(u64, u64)> = Default::default();
        let mut stack = vec![root];
        let mut n = 0;
        while let Some((x, o)) = stack.pop() {
            if !seen.insert((x, o)) {
                continue;
            }
            if x_to_move(x, o) {
                if threats(x, o) != 0 {
                    continue;
                }
                let m = self.strategy_move(x, o).expect("export: unproved X node");
                writeln!(out, "{x:016x} {o:016x} {m}")?;
                n += 1;
                stack.push((x | 1u64 << m, o));
            } else {
                let empty = !(x | o);
                let mut ms = empty;
                while ms != 0 {
                    let m = 1u64 << ms.trailing_zeros();
                    ms &= ms - 1;
                    let c = canonical(x, o | m);
                    if threats(c.0, c.1) == 0 || threats(c.1, c.0) != 0 {
                        stack.push(c);
                    }
                }
            }
        }
        Ok(n)
    }

    /// X's move in a proved X-to-move position: the VCF move if one exists, else a move to a
    /// child the search proved.
    pub fn strategy_move(&mut self, x: u64, o: u64) -> Option<u8> {
        if threats(o, x).count_ones() < 2 {
            if let Some(m) = self.vcf_move(x, o) {
                return Some(m);
            }
        }
        let mut ms = Self::moves(x, o);
        while ms != 0 {
            let m = ms.trailing_zeros() as u8;
            ms &= ms - 1;
            let c = canonical(x | 1u64 << m, o);
            if matches!(self.tt.get(&c), Some(&(0, _))) || self.eval(c.0, c.1) == Some(Value::XWin) {
                return Some(m);
            }
        }
        None
    }

    pub fn status(&self, k: (u64, u64)) -> Option<Value> {
        match self.tt.get(&k) {
            Some(&(0, _)) => Some(Value::XWin),
            Some(&(_, 0)) => Some(Value::NotXWin),
            _ => None,
        }
    }
}

pub fn parse_moves(s: &str) -> Result<(u64, u64), String> {
    let mut x = 0u64;
    let mut o = 0u64;
    for (i, tok) in s.split(|c: char| c == ',' || c.is_whitespace()).filter(|t| !t.is_empty()).enumerate() {
        let c: usize = tok.parse().map_err(|_| format!("bad cell {tok:?}"))?;
        if c >= N || (x | o) >> c & 1 == 1 {
            return Err(format!("illegal move {c}"));
        }
        if i % 2 == 0 { x |= 1u64 << c } else { o |= 1u64 << c }
    }
    Ok((x, o))
}
