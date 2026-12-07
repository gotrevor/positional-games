"""Pairing + region decomposition: a White (breaker) win criterion more general than a paving.

Position (B, W), Black to move.  Pick disjoint pairs M of free cells and a set R of free cells
(disjoint from M).  White's strategy: a Black move on a paired cell is answered by its partner;
a Black move in R by a winning breaker strategy for the residual game; anything else anywhere
(an extra White stone never hurts, rule R1).  A live placement containing a pair of M is safe.
Any other live placement p Black can complete outside R (each paired cell of p has its partner
outside p), so it survives only if White blocks p & R.  The residual game is maker-breaker on
the edges {p & R : p live, uncovered}, Black first, strictly alternating (every Black move is
answered in its own component).  A paving is the case R = {} with no uncovered placement.

decompose() asks SAT for (R, M) with |R| <= maxr and every uncovered placement keeping >= s
cells in R, solves the residual game exactly, and on a Black win adds a cut that holds for
every later candidate: Black's winning edge set E* (shrunk greedily) still wins whenever, for
each e in E*, some placement p with p & R inside e stays uncovered and gains no cell of the new
region outside R (edges only shrink, and extra Maker stones never hurt Maker).
"""
from __future__ import annotations

import time
from functools import lru_cache

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def maker_wins(edges, ncells):
    """Maker (Black) moves first, alternating, on cells 0..ncells-1; edges are bitmasks."""
    edges = tuple(sorted(set(edges)))
    full = (1 << ncells) - 1

    @lru_cache(maxsize=None)
    def mk(B, W):          # Maker to move: True = Maker wins
        live = [e for e in edges if not e & W]
        if not live:
            return False
        for e in live:
            need = e & ~B
            if need & (need - 1) == 0:
                return True
        free = full & ~B & ~W
        cand = 0
        for e in live:
            cand |= e & free
        return any(not bk(B | 1 << c, W) for c in range(ncells) if cand >> c & 1)

    @lru_cache(maxsize=None)
    def bk(B, W):          # Breaker to move: True = Breaker wins
        live = [e for e in edges if not e & W]
        if not live:
            return True
        threats = 0
        for e in live:
            need = e & ~B
            if need == 0:
                return False
            if need & (need - 1) == 0:
                threats |= need
        if threats:
            if threats & (threats - 1):
                return False
            return not mk(B, W | threats)
        free = full & ~B & ~W
        cand = 0
        for e in live:
            cand |= e & free
        if not cand:
            return True
        return any(not mk(B, W | 1 << c) for c in range(ncells) if cand >> c & 1)

    return mk(0, 0)


def _minimize(edges, ncells):
    es = sorted(set(edges), key=lambda e: -bin(e).count("1"))
    keep = list(es)
    for e in es:
        trial = [x for x in keep if x != e]
        if trial and maker_wins(trial, ncells):
            keep = trial
    return keep


def decompose(bd, B: int, W: int, maxr: int, s: int = 2, timeout: float = 60.0):
    """Returns ("white", R, pairs, edges) | ("none", tried) | ("timeout", tried).
    R and pairs in cell indices; edges as lists of cells."""
    deadline = time.time() + timeout
    free = bd.full & ~B & ~W
    live = [bd.placements[j] for j in range(len(bd.placements)) if not bd.placements[j] & W]
    for p in live:
        if p & B == p:
            return ("none", 0)
    pl = [[c for c in bd.cells(p & free)] for p in live]
    fcells = bd.cells(free)
    top = [0]

    def new():
        top[0] += 1
        return top[0]

    r = {c: new() for c in fcells}
    pairs = {}
    for cs in pl:
        for a in range(len(cs)):
            for b in range(a + 1, len(cs)):
                if (cs[a], cs[b]) not in pairs:
                    pairs[cs[a], cs[b]] = new()
    cover = [new() for _ in pl]
    cl = []
    inc = {c: [] for c in fcells}
    for (a, b), x in pairs.items():
        cl += [[-x, -r[a]], [-x, -r[b]]]
        inc[a].append(x)
        inc[b].append(x)

    def add_card(enc):
        top[0] = max(top[0], enc.nv)
        return enc.clauses

    for c in fcells:
        if len(inc[c]) > 1:
            cl += add_card(CardEnc.atmost(inc[c], 1, top_id=top[0], encoding=EncType.seqcounter))
    for j, cs in enumerate(pl):
        inside = [pairs[cs[a], cs[b]] for a in range(len(cs)) for b in range(a + 1, len(cs))]
        cl.append([-cover[j]] + inside)
        for x in inside:
            cl.append([-x, cover[j]])
        if len(cs) < s:
            cl.append([cover[j]])
            continue
        sel = new()
        enc = CardEnc.atleast([r[c] for c in cs], s, top_id=top[0], encoding=EncType.seqcounter)
        cl += [[-sel] + c for c in add_card(enc)]
        cl.append([cover[j], sel])
    if fcells:
        cl += add_card(CardEnc.atmost([r[c] for c in fcells], maxr, top_id=top[0],
                                      encoding=EncType.seqcounter))
    sat = Solver(name="cadical195", bootstrap_with=cl)
    tried = 0
    try:
        while True:
            if time.time() > deadline:
                return ("timeout", tried)
            if not sat.solve():
                return ("none", tried)
            m = set(x for x in sat.get_model() if x > 0)
            Rc = [c for c in fcells if r[c] in m]
            idx = {c: k for k, c in enumerate(Rc)}
            tried += 1
            rmask = [sum(1 << idx[c] for c in cs if c in idx) for cs in pl]
            edges = [rmask[j] for j in range(len(pl)) if cover[j] not in m]
            if not maker_wins(edges, len(Rc)):
                prs = sorted(k for k, v in pairs.items() if v in m)
                es = sorted({tuple(Rc[k] for k in range(len(Rc)) if e >> k & 1) for e in edges})
                return ("white", Rc, prs, es)
            ys = []
            for e in _minimize(edges, len(Rc)):
                y = new()
                ys.append(y)
                for j, cs in enumerate(pl):
                    if rmask[j] & ~e == 0:
                        sat.add_clause([-y, cover[j]] + [r[c] for c in cs if c not in idx])
            sat.add_clause(ys)
    finally:
        sat.delete()
