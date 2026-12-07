"""Shared game model for the search code (NOT used by the checker).

Board: R rows x C cols, cell index i = r*C + c.  A shape is a set of (x, y) = (col, row)
offsets.  Positions are pairs of int bitmasks (B, W).  Placements are int bitmasks.
"""
from __future__ import annotations

SHAPES = {
    # name: cells (x, y).  Names follow Harary / Wikipedia "Harary's generalized tic-tac-toe".
    "monomino": [(0, 0)],
    "domino": [(0, 0), (1, 0)],
    "I3": [(0, 0), (1, 0), (2, 0)],
    "V3": [(0, 0), (1, 0), (0, 1)],
    "I4": [(0, 0), (1, 0), (2, 0), (3, 0)],             # Skinny
    "L4": [(0, 0), (1, 0), (2, 0), (0, 1)],             # Elly
    "T4": [(0, 0), (1, 0), (2, 0), (1, 1)],             # Knobby
    "Z4": [(0, 0), (1, 0), (1, 1), (2, 1)],             # Tippy
    "O4": [(0, 0), (1, 0), (0, 1), (1, 1)],             # Fatty
    "N5": [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1)],
    "L5": [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1)],
    "Y5": [(0, 0), (1, 0), (2, 0), (3, 0), (1, 1)],
    "snaky": [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)],  # HSP 2007 Fig. 1
}
ALIASES = {"skinny": "I4", "elly": "L4", "knobby": "T4", "tippy": "Z4", "fatty": "O4"}


def shape_cells(name: str):
    name = ALIASES.get(name, name)
    return SHAPES[name]


def orientations(shape):
    out = set()
    for flip in (False, True):
        pts = [(x, -y) if flip else (x, y) for x, y in shape]
        for _ in range(4):
            pts = [(-y, x) for x, y in pts]
            mx, my = min(p[0] for p in pts), min(p[1] for p in pts)
            out.add(tuple(sorted((x - mx, y - my) for x, y in pts)))
    return sorted(out)


class Board:
    def __init__(self, R: int, C: int, shape):
        self.R, self.C, self.N = R, C, R * C
        self.shape = list(shape)
        self.full = (1 << self.N) - 1
        pl = set()
        for o in orientations(self.shape):
            w = max(p[0] for p in o) + 1
            h = max(p[1] for p in o) + 1
            for dx in range(C - w + 1):
                for dy in range(R - h + 1):
                    m = 0
                    for x, y in o:
                        m |= 1 << ((y + dy) * C + (x + dx))
                    pl.add(m)
        self.placements = sorted(pl)
        self.k = len(self.shape)
        self.cell_pl = [[j for j, p in enumerate(self.placements) if p >> i & 1] for i in range(self.N)]
        self.perms = self._symmetries()
        self._tables = [self._perm_table(p) for p in self.perms]

    # ---- symmetry -------------------------------------------------------------------------
    def _symmetries(self):
        R, C = self.R, self.C
        maps = [lambda r, c: (r, c), lambda r, c: (R - 1 - r, c),
                lambda r, c: (r, C - 1 - c), lambda r, c: (R - 1 - r, C - 1 - c)]
        if R == C:
            maps += [lambda r, c: (c, r), lambda r, c: (C - 1 - c, r),
                     lambda r, c: (c, R - 1 - r), lambda r, c: (C - 1 - c, R - 1 - r)]
        perms = []
        for f in maps:
            perm = []
            for i in range(self.N):
                r2, c2 = f(i // C, i % C)
                perm.append(r2 * C + c2)
            if perm not in perms:
                perms.append(perm)
        return perms

    def _perm_table(self, perm):
        nb = (self.N + 7) // 8
        tab = []
        for k in range(nb):
            row = []
            for v in range(256):
                m = 0
                for b in range(8):
                    i = 8 * k + b
                    if v >> b & 1 and i < self.N:
                        m |= 1 << perm[i]
                row.append(m)
            tab.append(row)
        return tab

    def apply(self, g: int, mask: int) -> int:
        tab = self._tables[g]
        m = 0
        k = 0
        while mask:
            m |= tab[k][mask & 255]
            mask >>= 8
            k += 1
        return m

    def inverse(self, g: int) -> int:
        perm = self.perms[g]
        inv = [0] * self.N
        for i, j in enumerate(perm):
            inv[j] = i
        return self.perms.index(inv)

    # ---- position helpers -----------------------------------------------------------------
    def live(self, W: int):
        return [p for p in self.placements if not p & W]

    def black_won(self, B: int) -> bool:
        return any(p & B == p for p in self.placements)

    def cells(self, mask: int):
        out = []
        while mask:
            low = mask & -mask
            out.append(low.bit_length() - 1)
            mask ^= low
        return out

    def name(self, i: int) -> str:
        r, c = divmod(i, self.C)
        return f"{chr(ord('a') + c)}{r + 1}"

    def render(self, B: int, W: int, marks=None) -> str:
        rows = []
        for r in reversed(range(self.R)):
            s = []
            for c in range(self.C):
                i = r * self.C + c
                ch = "X" if B >> i & 1 else "O" if W >> i & 1 else "."
                if marks and i in marks:
                    ch = marks[i]
                s.append(ch)
            rows.append(f"{r + 1:2d} " + " ".join(s))
        rows.append("   " + " ".join(chr(ord('a') + c) for c in range(self.C)))
        return "\n".join(rows)


def popcount(x: int) -> int:
    return bin(x).count("1")
