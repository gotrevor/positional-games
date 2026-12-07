//! 4x4x4 board geometry.  Cell numbering follows Patashnik (1980) and Allis (1994):
//! cell = 16*z + 4*y + x, so cells 0..15 are the first layer.

use std::sync::OnceLock;

pub const N: usize = 64;

pub fn coords(c: usize) -> (i32, i32, i32) {
    ((c % 4) as i32, ((c / 4) % 4) as i32, (c / 16) as i32)
}

pub fn cell(x: i32, y: i32, z: i32) -> usize {
    (16 * z + 4 * y + x) as usize
}

/// The 76 winning lines as bitmasks.
pub fn lines() -> &'static [u64] {
    static LINES: OnceLock<Vec<u64>> = OnceLock::new();
    LINES.get_or_init(|| {
        let mut out: Vec<u64> = Vec::new();
        for dx in -1..=1 {
            for dy in -1..=1 {
                for dz in -1..=1 {
                    if (dx, dy, dz) == (0, 0, 0) {
                        continue;
                    }
                    for c in 0..N {
                        let (x, y, z) = coords(c);
                        let (ex, ey, ez) = (x + 3 * dx, y + 3 * dy, z + 3 * dz);
                        if !(0..4).contains(&ex) || !(0..4).contains(&ey) || !(0..4).contains(&ez) {
                            continue;
                        }
                        let mut m = 0u64;
                        for k in 0..4 {
                            m |= 1u64 << cell(x + k * dx, y + k * dy, z + k * dz);
                        }
                        if !out.contains(&m) {
                            out.push(m);
                        }
                    }
                }
            }
        }
        out
    })
}

/// Number of lines through each cell (7 for the 16 "7-cubes", 4 for the 48 "4-cubes").
pub fn degree(c: usize) -> usize {
    lines().iter().filter(|&&l| l >> c & 1 == 1).count()
}

/// Cells where `a` would complete a line (lines with 3 of `a`, none of `d`).
#[inline]
pub fn threats(a: u64, d: u64) -> u64 {
    let mut t = 0u64;
    for &l in lines() {
        if l & d == 0 && (l & a).count_ones() == 3 {
            t |= l & !a;
        }
    }
    t
}

/// Cells that would give `a` a new threat: the empty cells of lines with 2 of `a`, none of `d`.
#[inline]
pub fn threat_makers(a: u64, d: u64) -> u64 {
    let mut t = 0u64;
    for &l in lines() {
        if l & d == 0 && (l & a).count_ones() == 2 {
            t |= l & !a;
        }
    }
    t
}

pub fn has_line(a: u64) -> bool {
    lines().iter().any(|&l| l & a == l)
}

pub fn render(x: u64, o: u64) -> String {
    let mut s = String::new();
    for y in 0..4 {
        for z in 0..4 {
            for xx in 0..4 {
                let c = cell(xx, y, z);
                s.push(if x >> c & 1 == 1 { 'X' } else if o >> c & 1 == 1 { 'O' } else { '.' });
            }
            s.push_str("  ");
        }
        s.push('\n');
    }
    s
}

/// Pairing (blocking) strategy for O: true iff every line still open to X (no O stone) can be
/// given its own pair of empty cells, all pairs disjoint.  Then O draws at least: whenever X
/// takes a paired cell, O takes its partner, so X never completes a line.  This is the qubic
/// analogue of Connect Four's claimeven-style knowledge rules: a static proof that X cannot win.
pub fn o_pairing_holds(x: u64, o: u64) -> bool {
    let empty = !(x | o);
    let mut live: [u64; 76] = [0; 76];
    let mut n = 0;
    for &l in lines() {
        if l & o == 0 {
            let e = l & empty;
            if e.count_ones() < 2 {
                return false;
            }
            live[n] = e;
            n += 1;
        }
    }
    if 2 * n as u32 > empty.count_ones() {
        return false;
    }
    // Bipartite matching: two slots per live line, each cell used once (Kuhn's algorithm).
    let mut owner = [usize::MAX; 64];
    fn try_slot(s: usize, live: &[u64], owner: &mut [usize; 64], seen: &mut u64) -> bool {
        let mut cs = live[s / 2] & !*seen;
        while cs != 0 {
            let c = cs.trailing_zeros() as usize;
            cs &= cs - 1;
            *seen |= 1u64 << c;
            if owner[c] == usize::MAX || try_slot(owner[c], live, owner, seen) {
                owner[c] = s;
                return true;
            }
        }
        false
    }
    for s in 0..2 * n {
        let mut seen = 0u64;
        if !try_slot(s, &live[..n], &mut owner, &mut seen) {
            return false;
        }
    }
    true
}
