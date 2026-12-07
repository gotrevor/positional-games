"""Features of a White reply, for the learned White move order (white.py --oracle).

At a White-to-move position (B includes Black's last stone b; W; `live` = indices of placements
with no White stone), every candidate reply c gets:

  live0-5    log(1 + live placements through c holding k Black stones), k = 0..5
  liveb0-5   the same, counting only placements that also contain b
  dist1-4    Chebyshev distance c - b, one-hot 1, 2, 3, 4+
  off..      the sorted (|dx|, |dy|) from b for distance <= 2, one-hot
  edge0-3    distance from c to the nearest edge, one-hot 0, 1, 2, 3+
  nearB/W    log(1 + Black / White stones within distance 1 of c)
  core       log(1 + c's count in the core order: placements of the last UNSAT core plus live
             placements through b that contain c) - the search's own order key
  crank0-6   c's rank in the core order (by count, then white.py's score), one-hot 0..5, 6+
  trank0-6   c's rank by live threat score (sum of 8^k over live placements through c), 0..5, 6+

Pure Python: the search scores ~60 cells per White node with it.
"""
import math

from game import popcount

OFFSETS = [(0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
NAMES = ([f"live{k}" for k in range(6)] + [f"liveb{k}" for k in range(6)]
         + [f"dist{d}" for d in (1, 2, 3, 4)] + [f"off{o[0]}{o[1]}" for o in OFFSETS]
         + [f"edge{e}" for e in (0, 1, 2, 3)] + ["nearB", "nearW", "core"]
         + [f"crank{r}" for r in range(7)] + [f"trank{r}" for r in range(7)])
F = len(NAMES)
LOG1P = [math.log1p(i) for i in range(64)]


def lg(x):
    return LOG1P[x] if x < 64 else math.log1p(x)


def nbr_masks(bd):
    if not hasattr(bd, "_nbr"):
        R, C = bd.R, bd.C
        bd._nbr = [sum(1 << (r2 * C + c2) for r2 in range(max(0, i // C - 1), min(R, i // C + 2))
                       for c2 in range(max(0, i % C - 1), min(C, i % C + 2))) & ~(1 << i)
                   for i in range(R * C)]
        bd._pcells = [list(bd.cells(p)) for p in bd.placements]
    return bd._nbr


def core_counts(bd, B, W, free, core, b):
    """The search's core-order key: white.py solveW's cnt."""
    cnt = {}
    for j in core:
        for c in bd.cells(bd.placements[j] & free):
            cnt[c] = cnt.get(c, 0) + 1
    for j in bd.cell_pl[b]:
        p = bd.placements[j]
        if not p & W:
            for c in bd.cells(p & free):
                cnt[c] = cnt.get(c, 0) + 1
    return cnt


def wscore(bd, B, c):
    """white.py WhiteProver.score (all placements, Black count)."""
    s = 0
    for j in bd.cell_pl[c]:
        s += 1 << (3 * popcount(bd.placements[j] & B))
    return s


def features(bd, B, W, b, cands, live, cnt):
    """One feature list per candidate (same order as cands)."""
    nbr = nbr_masks(bd)
    N, C = bd.N, bd.C
    lv = [[0] * 6 for _ in range(N)]
    lvb = [[0] * 6 for _ in range(N)]
    thr = [0] * N
    bbit = 1 << b
    for j in live:
        p = bd.placements[j]
        k = popcount(p & B)
        if k > 5:
            continue
        hb = p & bbit
        w8 = 1 << (3 * k)
        for c in bd._pcells[j]:
            lv[c][k] += 1
            thr[c] += w8
            if hb:
                lvb[c][k] += 1
    corder = sorted(cnt, key=lambda c: (-cnt[c], -wscore(bd, B, c)))
    crank = {c: i for i, c in enumerate(corder)}
    torder = sorted(cands, key=lambda c: -thr[c])
    trank = {c: i for i, c in enumerate(torder)}
    br, bc = divmod(b, C)
    out = []
    for c in cands:
        x = [0.0] * F
        r, cc = divmod(c, C)
        lc, lbc = lv[c], lvb[c]
        for k in range(6):
            x[k] = lg(lc[k])
            x[6 + k] = lg(lbc[k])
        dx, dy = abs(cc - bc), abs(r - br)
        d = dx if dx > dy else dy
        x[12 + (d if d < 4 else 4) - 1] = 1.0
        o = (dx, dy) if dx <= dy else (dy, dx)
        if o in OFFSETS:
            x[16 + OFFSETS.index(o)] = 1.0
        e = min(r, bd.R - 1 - r, cc, C - 1 - cc)
        x[21 + (e if e < 3 else 3)] = 1.0
        x[25] = lg(popcount(nbr[c] & B))
        x[26] = lg(popcount(nbr[c] & W))
        x[27] = lg(cnt.get(c, 0))
        x[28 + min(crank.get(c, 6), 6)] = 1.0
        x[35 + min(trank[c], 6)] = 1.0
        out.append(x)
    return out


def rank(bd, B, W, b, cands, live, cnt, w):
    """cands sorted by the linear oracle w (best first)."""
    xs = features(bd, B, W, b, cands, live, cnt)
    sc = [sum(wi * xi for wi, xi in zip(w, x)) for x in xs]
    return [c for _, c in sorted(zip(sc, cands), key=lambda t: -t[0])]
