"""Exhaustive minimax for tiny boards: a THIRD, independent instrument (shares no code with
src/ or checker/).  Only used for consistency tests, never as a source of 'expected' values
for the literature controls."""
from functools import lru_cache


def placements(R, C, shape):
    forms = set()
    for refl in (1, -1):
        pts = [(x, refl * y) for x, y in shape]
        for _ in range(4):
            pts = [(-y, x) for x, y in pts]
            mx, my = min(p[0] for p in pts), min(p[1] for p in pts)
            forms.add(frozenset((x - mx, y - my) for x, y in pts))
    out = set()
    for f in forms:
        for r in range(R):
            for c in range(C):
                cells = [(r + y) * C + (c + x) for x, y in f if r + y < R and c + x < C]
                if len(cells) == len(f):
                    m = 0
                    for i in cells:
                        m |= 1 << i
                    out.add(m)
    return sorted(out)


def black_wins(R, C, shape, B0=0, W0=0):
    pls = placements(R, C, shape)
    full = (1 << (R * C)) - 1

    @lru_cache(maxsize=None)
    def bmove(B, W):                       # Black to move: can Black force a win?
        live = [p for p in pls if not p & W]
        if not live:
            return False
        free = full & ~B & ~W
        cand = 0
        for p in live:
            cand |= p & free
        moves = [i for i in range(R * C) if cand >> i & 1]
        for b in moves:
            nb = B | (1 << b)
            if any(p & nb == p for p in live):
                return True
        for b in moves:
            nb = B | (1 << b)
            nfree = free & ~(1 << b)
            if not nfree:
                continue
            if all(bmove(nb, W | (1 << w)) for w in range(R * C) if nfree >> w & 1):
                return True
        return False

    return bmove(B0, W0)
