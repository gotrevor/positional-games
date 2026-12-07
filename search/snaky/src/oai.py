#!/usr/bin/env -S uv run --quiet python3
"""OpenAI's 21-move Snaky strategy as a move hint (github.com/openai/math, family 187).

Their certificate is a list of cards.  A combination card has a pivot and children; Maker
claims the placed pivot, and after Breaker's reply the strategy moves to the first child whose
placed envelope avoids that reply.  A base card is a Snaky missing one cell.  Card 727 starts
at (8, 8) on the empty board; its envelope lies inside 17x17.

`hint(B, W)` maps a 15x15 position (Black to move, Black's first stone at h8 = their (8, 8))
under each board symmetry fixing h8, searches for an order of the White stones under which the
strategy's Maker moves are exactly Black's stones, and returns the strategy's next Maker move,
if it lies on the board.  It is only a hint: the solver still proves everything itself.

    oai.py hint --black h8,g8 --white h7,f8      prints the hinted move (or "none")
    oai.py line "8,7;10,8"                       their Maker moves against Breaker replies
"""
import argparse
import os

# A clone of github.com/openai/math: preprints/Snaky-in-21-Maker-moves-September-25-2026/verification/certificate.txt
CERT = os.environ.get("SNAKY_OAI_CERT", "certificate.txt")
SYM = "0123456789ABCDEFG"
SNAKE = [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)]
N, CENTER = 15, 7          # our 15x15, h8 = (7, 7); their (8, 8) = ours + 1


def _pt(s):
    return SYM.index(s[0]), SYM.index(s[1])


def _placement(s, dx, dy):
    def f(p):
        x, y = p
        if s & 2:
            x = -x
        if s & 4:
            y = -y
        if s & 1:
            x, y = y, x
        return x + dx, y + dy
    return f


def _ident(p):
    return p


class Strategy:
    def __init__(self, path=CERT):
        self.cards = [("base", frozenset(SNAKE), p) for p in SNAKE]
        self.env = [frozenset(SNAKE) for _ in SNAKE]
        for line in open(path):
            words = line.replace("(", " ( ").replace(")", " ) ").split()
            it = iter(words + [")"])
            next(it)
            node = self._parse(it)
            self.cards.append(node)
            self.env.append(frozenset(self._env(node)))
        assert len(self.cards) == 728 and len(self.env[727]) == 251

    def _parse(self, it):
        p = _pt(next(it))
        ch = []
        while True:
            w = next(it)
            if w == ")":
                break
            if w == "(":
                ch.append(("inline", self._parse(it)))
            else:
                parts = w.split(":")
                G = _ident if len(parts) == 1 else _placement(int(parts[1][0]), *_pt(parts[1][1:]))
                ch.append(("ref", int(parts[0]), G))
        return ("comb", p, ch)

    def _env(self, node):
        if node[0] == "base":
            return set(node[1])
        T = {node[1]}
        for c in node[2]:
            T |= self._cenv(c)
        return T

    def _cenv(self, c):
        if c[0] == "inline":
            return self._env(c[1])
        return {c[2](q) for q in self.env[c[1]]}

    def start(self):
        return self.cards[727], _ident

    def maker(self, state):
        """The strategy's Maker cell in `state` (their coordinates)."""
        node, F = state
        return F(node[2]) if node[0] == "base" else F(node[1])

    def after(self, state, r):
        """State after Maker's move and Breaker's reply r, or None (base card: Maker has won)."""
        node, F = state
        if node[0] == "base":
            return None
        for c in node[2]:
            if r not in {F(q) for q in self._cenv(c)}:
                if c[0] == "inline":
                    return c[1], F
                return self.cards[c[1]], (lambda F, G: lambda p: F(G(p)))(F, c[2])
        return None


def _syms(n=N):
    """The 8 symmetries of the n x n board (n odd) fixing the center, as maps on (x, y)."""
    CENTER = n // 2
    out = []
    for s in range(8):
        def f(p, s=s):
            x, y = p[0] - CENTER, p[1] - CENTER
            if s & 2:
                x = -x
            if s & 4:
                y = -y
            if s & 1:
                x, y = y, x
            return x + CENTER, y + CENTER
        out.append(f)
    return out


def _inverse(f, n=N):
    table = {f((x, y)): (x, y) for x in range(n) for y in range(n)}
    return lambda p: table[p]


_STRAT = None


def hint(B, W, n=N):
    """B, W: our cell indices (row-major n x n, n odd; their pivot (8, 8) = our center).  The
    hinted Black cell index, or None (also when the hinted move is off the board)."""
    global _STRAT
    if len(B) != len(W):        # Black to move
        return None
    if not os.path.exists(CERT):
        return None
    if _STRAT is None:
        _STRAT = Strategy()
    S = _STRAT
    off = 8 - n // 2                    # ours + off = theirs
    xy = lambda c: (c % n, c // n)
    for g in _syms(n):
        Bt = {(x + off, y + off) for x, y in (g(xy(c)) for c in B)}   # their coordinates
        Wt = [(x + off, y + off) for x, y in (g(xy(c)) for c in W)]
        st = S.start()

        def dfs(st, Bleft, Wleft):
            m = S.maker(st)
            if not Bleft:
                return m if not Wleft else None
            if m not in Bleft:
                return None
            for r in Wleft:
                nxt = S.after(st, r)
                if nxt is not None:
                    got = dfs(nxt, Bleft - {m}, [w for w in Wleft if w != r])
                    if got is not None:
                        return got
            return None
        m = dfs(st, Bt, Wt)
        if m is not None:
            x, y = m[0] - off, m[1] - off
            if 0 <= x < n and 0 <= y < n:
                gx, gy = _inverse(g, n)((x, y))
                c = gy * n + gx
                if c not in B and c not in W:
                    return c
    return None


def _cell(name, n=N):
    return (int(name[1:]) - 1) * n + "abcdefghijklmno".index(name[0])


def _name(c, n=N):
    return f"{'abcdefghijklmno'[c % n]}{c // n + 1}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    h = sub.add_parser("hint")
    h.add_argument("--black", default="")
    h.add_argument("--white", default="")
    h.add_argument("--n", type=int, default=N, help="board side (odd; first stone at the center)")
    ln = sub.add_parser("line")
    ln.add_argument("replies", help='their coordinates, e.g. "8,7;10,8"')
    a = ap.parse_args()
    if a.cmd == "hint":
        B = [_cell(x, a.n) for x in a.black.split(",") if x]
        W = [_cell(x, a.n) for x in a.white.split(",") if x]
        c = hint(B, W, a.n)
        print(_name(c, a.n) if c is not None else "none")
    else:
        S = Strategy()
        st = S.start()
        out = []
        for r in [tuple(map(int, t.split(","))) for t in a.replies.split(";") if t] + [None]:
            m = S.maker(st)
            out.append(f"M{m}")
            if r is None or (st := S.after(st, r)) is None:
                break
            out.append(f"B{r}")
        print(" ".join(out))


if __name__ == "__main__":
    main()
