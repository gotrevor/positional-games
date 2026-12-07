"""Heuristic self-play for the weak (maker-breaker) game, plus a sound VCF solver.

Purpose: probe large boards (12x12-15x15 and up) for a *Black* win, which is the
only finite result that settles Snaky (a Black win on n x n lifts to the plane; a White win
never does).  Policies are untrusted move pickers.  The one trusted output is a VCF proof,
exported in snaky-cert-v1 and checked by checker/check.py.

Vocabulary (k = shape size, 6 for Snaky):
  five      a live placement holding k-1 Black stones; its one free cell is a *threat*.
            White must block it at once or lose (the weak game has no White counter-threats).
  four      a live placement holding k-2 Black stones.
  VCF       "victory by continuous fives": every Black move creates >= 1 five, all fives share
            one threat cell t (White's only move), until a move creates two distinct threats
            (a double five) or Black already has a five on move.  Every line is forced, so a
            found VCF is a proof.  Certificate shape per step: Black plays c; the White node
            has zone {t}, reply t, and a pass child "play t, won" (rule R5, since
            supp(pass) & free = {t}).

Policies (eval = sum over live placements through a cell of base**blackcount):
  Black  "greedy"  win if a five is on; else play a VCF if one exists within --vcf-depth;
                   else the best-eval cell (softmax noise at temperature T).
  White  "steal"   block a threat if there is one; else take Black's best-eval cell.
         "hsp"     block a threat; else the cell hitting the most-advanced live placements
                   (steep base 16), HSP's "attack the snaky with fewest free cells".
         "vcf"     block a threat; else if Black would have a VCF after a White pass, play the
                   candidate in supp(that VCF) that leaves Black no VCF (R5: a move outside the
                   support cannot help); fall back to hsp.
"""
from __future__ import annotations

import math
import random

from game import Board


class Game:
    """Incremental position: per-placement Black/White counts and the live-five set."""

    def __init__(self, bd: Board):
        self.bd = bd
        self.k = bd.k
        self.N = bd.N
        self.pcells = [bd.cells(p) for p in bd.placements]
        self.cell_pl = bd.cell_pl
        self.P = len(self.pcells)
        self.color = [0] * self.N          # 0 free, 1 Black, 2 White
        self.bcnt = [0] * self.P
        self.wcnt = [0] * self.P
        self.fives = set()                 # live placements with k-1 Black stones
        self.fours = set()                 # live placements with k-2 Black stones
        self.B = 0
        self.W = 0
        self.hist = []

    def free(self, c):
        return self.color[c] == 0

    def play(self, c, who):
        assert self.color[c] == 0, c
        self.color[c] = who
        self.hist.append((c, who))
        if who == 1:
            self.B |= 1 << c
            k = self.k
            for j in self.cell_pl[c]:
                b = self.bcnt[j] = self.bcnt[j] + 1
                if self.wcnt[j] == 0:
                    if b == k - 2:
                        self.fours.add(j)
                    elif b == k - 1:
                        self.fours.discard(j)
                        self.fives.add(j)
                    elif b == k:
                        self.fives.discard(j)
        else:
            self.W |= 1 << c
            for j in self.cell_pl[c]:
                self.wcnt[j] += 1
                self.fives.discard(j)
                self.fours.discard(j)

    def undo(self):
        c, who = self.hist.pop()
        self.color[c] = 0
        if who == 1:
            self.B &= ~(1 << c)
            k = self.k
            for j in self.cell_pl[c]:
                b = self.bcnt[j] = self.bcnt[j] - 1
                if self.wcnt[j] == 0:
                    if b == k - 1:
                        self.fives.add(j)
                    elif b == k - 2:
                        self.fives.discard(j)
                        self.fours.add(j)
                    elif b == k - 3:
                        self.fours.discard(j)
        else:
            self.W &= ~(1 << c)
            for j in self.cell_pl[c]:
                w = self.wcnt[j] = self.wcnt[j] - 1
                if w == 0:
                    if self.bcnt[j] == self.k - 1:
                        self.fives.add(j)
                    elif self.bcnt[j] == self.k - 2:
                        self.fours.add(j)

    def black_won(self):
        return any(self.bcnt[j] == self.k and self.wcnt[j] == 0 for j in range(self.P))

    def won_placement(self):
        for j in range(self.P):
            if self.bcnt[j] == self.k and self.wcnt[j] == 0:
                return j
        return None

    def missing(self, j):
        for c in self.pcells[j]:
            if self.color[c] == 0:
                return c
        raise AssertionError("five with no free cell")

    def threats(self):
        """{threat cell: one five through it}."""
        out = {}
        for j in sorted(self.fives):       # sorted: deterministic, mirrored by core/ (Rust)
            out.setdefault(self.missing(j), j)
        return out

    def eval_cells(self, base):
        """Sum over live placements through each free cell of base**blackcount."""
        sc = [0.0] * self.N
        pw = [base ** i for i in range(self.k + 1)]
        for j in range(self.P):
            if self.wcnt[j]:
                continue
            v = pw[self.bcnt[j]]
            for c in self.pcells[j]:
                sc[c] += v
        return {c: sc[c] for c in range(self.N) if self.color[c] == 0 and sc[c] > 0}

    def four_cells(self):
        """Free cells c such that Black at c creates a five (c lies in a live four)."""
        out = set()
        col = self.color
        for j in self.fours:
            for c in self.pcells[j]:
                if col[c] == 0:
                    out.add(c)
        return out


class VCF:
    """Depth-limited VCF search with a failure table.  Black to move."""

    def __init__(self, g: Game, max_nodes=200000):
        self.g = g
        self.fail = {}
        self.nodes = 0
        self.max_nodes = max_nodes

    def solve(self, depth):
        """Return a line [(c, t, j_t)] ... ending in a terminal, or None.

        Line items: ("five", c, t, j) = Black c, forced White t (j: a five through t);
                    ("win", c, j)     = Black c completes placement j;
                    ("double", c, t1, j1, t2, j2) = Black c makes two threats t1 != t2.
        """
        g = self.g
        thr = g.threats()
        if thr:
            t, j = next(iter(thr.items()))
            return [("win", t, j)]
        return self._solve(depth)

    def _solve(self, depth):
        g = self.g
        if depth <= 0 or self.nodes >= self.max_nodes:
            return None
        key = (g.B, g.W)
        if self.fail.get(key, -1) >= depth:
            return None
        self.nodes += 1
        cands = g.four_cells()
        # order: cells creating more fives first, then by eval
        scored = []
        for c in cands:
            g.play(c, 1)
            thr = g.threats()
            g.undo()
            scored.append((-len(thr), c, thr))
        scored.sort()
        for _, c, thr in scored:
            if len(thr) >= 2:
                (t1, j1), (t2, j2) = sorted(thr.items())[:2]
                return [("double", c, t1, j1, t2, j2)]
        for _, c, thr in scored:
            if len(thr) != 1:
                continue
            (t, j), = thr.items()
            g.play(c, 1)
            g.play(t, 2)
            sub = self._solve(depth - 1)
            g.undo()
            g.undo()
            if sub is not None:
                return [("five", c, t, j)] + sub
        self.fail[key] = depth
        return None


def vcf_support(g: Game, line):
    """All cells a VCF line mentions (Black moves, forced White cells, completed placements)."""
    s = set()
    for it in line:
        if it[0] == "five":
            _, c, t, j = it
            s |= {c, t} | set(g.pcells[j])
        elif it[0] == "win":
            _, c, j = it
            s |= {c} | set(g.pcells[j])
        else:
            _, c, t1, j1, t2, j2 = it
            s |= {c, t1, t2} | set(g.pcells[j1]) | set(g.pcells[j2])
    return s


def emit_vcf(g: Game, line, add):
    """Append a VCF line's certificate nodes via add(node) -> id; return the root id."""
    def won(j):
        return add({"won": list(g.pcells[j])})

    def build(i):
        it = line[i]
        if it[0] == "win":
            _, c, j = it
            return add({"play": c, "next": won(j)})
        if it[0] == "double":
            _, c, t1, j1, t2, j2 = it
            pass_n = add({"play": t1, "next": won(j1)})
            after = add({"play": t2, "next": won(j2)})
            wn = add({"zone": [t1], "replies": [[t1, after]], "pass": pass_n})
            return add({"play": c, "next": wn})
        _, c, t, j = it
        pass_n = add({"play": t, "next": won(j)})
        child = build(i + 1)
        wn = add({"zone": [t], "replies": [[t, child]], "pass": pass_n})
        return add({"play": c, "next": wn})

    return build(0)


def cert_shell(g: Game, root, nodes):
    bd = g.bd
    return {"format": "snaky-cert-v1", "claim": "black", "rows": bd.R, "cols": bd.C,
            "shape": [list(p) for p in bd.shape], "black": bd.cells(g.B),
            "white": bd.cells(g.W), "root": root, "nodes": nodes}


def vcf_cert(g: Game, line):
    """snaky-cert-v1 Black certificate for a VCF line from g's current position."""
    nodes = []

    def add(n):
        nodes.append(n)
        return len(nodes) - 1

    return cert_shell(g, emit_vcf(g, line, add), nodes)


def pick(scores, temp, rng):
    """argmax at temp 0, else softmax over log-scores (ties broken by rng)."""
    if not scores:
        return None
    items = list(scores.items())
    if temp <= 0:
        m = max(v for _, v in items)
        best = [c for c, v in items if v == m]
        return rng.choice(sorted(best))
    m = max(math.log(v) for _, v in items)
    ws = [math.exp((math.log(v) - m) / temp) for _, v in items]
    return rng.choices([c for c, _ in items], weights=ws)[0]


class Players:
    def __init__(self, g: Game, black="greedy", white="vcf", temp=0.0, vcf_depth=8,
                 vcf_nodes=20000, black_base=8.0, rng=None, lam_level=1, lam_depth=2,
                 lam_beam=8, lam_time=60.0, black_lam=None):
        self.g = g
        self.black, self.white = black, white
        self.temp = temp
        self.vcf_depth = vcf_depth
        self.vcf_nodes = vcf_nodes
        self.black_base = black_base
        self.rng = rng or random.Random(0)
        self.vcf_found = None          # (ply, line) of Black's first VCF in the game
        self.lam = (lam_level, lam_depth, lam_beam, lam_time)
        self.black_lam = black_lam or (lam_level, lam_depth)
        self.white_lost = None         # (ply, cert): every White reply refuted by lambda proofs

    def _lam(self, black=False):
        from lam import Lam
        L, D, beam, t = self.lam
        if black:
            L, D = self.black_lam
        return Lam(self.g, vcf_depth=self.vcf_depth, vcf_nodes=self.vcf_nodes, beam=beam,
                   timeout=t), L, D

    def black_move(self):
        g = self.g
        thr = g.threats()
        if thr:
            return min(thr)
        if self.vcf_depth > 0:
            line = VCF(g, self.vcf_nodes).solve(self.vcf_depth)
            if line is not None:
                if self.vcf_found is None:
                    self.vcf_found = (len(g.hist), line, vcf_cert(g, line))
                return line[0][1]
        if self.black == "lam":
            pr, L, D = self._lam(black=True)
            p = pr.solve(L, D)
            if p is not None and p[0] == "move":
                return p[1]
        return pick(g.eval_cells(self.black_base), self.temp, self.rng)

    def white_move(self):
        g = self.g
        thr = g.threats()
        if thr:
            return min(thr)            # >= 2 threats: lost anyway
        if self.white == "steal":
            return pick(g.eval_cells(self.black_base), 0, self.rng)
        hsp = g.eval_cells(16.0)
        if self.white == "hsp":
            return pick(hsp, 0, self.rng)
        if self.white == "lam":
            return self._white_lam(hsp)
        # "vcf": defend against Black's best forcing line (White passes = Black moves now)
        line = VCF(g, self.vcf_nodes).solve(self.vcf_depth) if self.vcf_depth > 0 else None
        if line is None:
            return pick(hsp, 0, self.rng)
        supp = [c for c in vcf_support(g, line) if g.free(c)]
        supp.sort(key=lambda c: -hsp.get(c, 0))
        for w in supp:
            g.play(w, 2)
            ok = VCF(g, self.vcf_nodes).solve(self.vcf_depth) is None
            g.undo()
            if ok:
                return w
        return supp[0] if supp else pick(hsp, 0, self.rng)


    def _white_lam(self, hsp):
        """Defend against Black's lambda proof after a White pass; record a refutation."""
        g = self.g
        pr, L, D = self._lam()
        pp = pr.solve(L, D)
        if pp is None:
            return pick(hsp, 0, self.rng)
        Z = sorted(c for c in pr.supp(pp) if g.free(c))
        replies = []
        for w in sorted(Z, key=lambda c: -hsp.get(c, 0)):
            g.play(w, 2)
            r = pr.solve(L, D)
            g.undo()
            if r is None:
                return w               # survives the lambda attack (or the clock ran out)
            replies.append((w, r))
        if self.white_lost is None and g.hist and g.hist[-1][1] == 1:
            c = g.hist[-1][0]
            g.undo()
            cert = pr.cert(("move", c, Z, replies, pp))
            self.white_lost = (len(g.hist), cert)
            g.play(c, 1)
        return Z[0] if Z else pick(hsp, 0, self.rng)


def play_game(bd: Board, seed=0, max_plies=None, **kw):
    """One game from the empty board.  Returns a record dict."""
    g = Game(bd)
    rng = random.Random(seed)
    pl = Players(g, rng=rng, **kw)
    max_plies = max_plies or bd.N
    winner = None
    while len(g.hist) < max_plies:
        c = pl.black_move()
        if c is None:
            break
        g.play(c, 1)
        if g.black_won():
            winner = "black"
            break
        c = pl.white_move()
        if c is None:
            break
        g.play(c, 2)
    if winner is None:
        winner = "white"
    rec = {"winner": winner, "plies": len(g.hist),
           "black_moves": sum(1 for _, w in g.hist if w == 1),
           "moves": [[c, w] for c, w in g.hist], "seed": seed}
    if pl.vcf_found is not None:
        ply, line, cert = pl.vcf_found
        rec["vcf_ply"] = ply
        rec["vcf_len"] = len(line)
        rec["vcf_cert"] = cert
    if pl.white_lost is not None:
        ply, cert = pl.white_lost
        rec["lost_ply"] = ply              # Black to move here, Black's move ply//2 + 1
        rec["lost_cert"] = cert
    if winner == "black":
        rec["won"] = g.pcells[g.won_placement()]
    return rec
