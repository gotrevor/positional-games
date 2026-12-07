"""Proof-number search for the White (breaker) side, with kappa pruning.

kappa(P) = fewest extra White stones after which P admits a paving (oracle.kappa).  Black stones
only remove options, so a White tree from P that ends in pavings within d replies needs
kappa(P) <= d.  That gives:

  * PRUNING: a Black-to-move node with depth d left is refuted (for this depth) as soon as
    some Black move b has kappa(P+b) > d: one SAT call "<= d stones + paving at P+b".
  * ORDERING: White's candidate replies at P+b are the cells of minimum-stone solutions of
    "<= kappa stones + paving" (enumerated with already-found cells forbidden), not a beam
    of UNSAT-core counts.
  * LOWER BOUNDS passed down: after White's reply w, kappa(P+b+w) >= kappa(P+b) - 1, so the
    child skips the paving queries that must be UNSAT.

Search: proof-number search (White = OR at White-to-move nodes, AND at Black-to-move nodes),
iterated over the depth bound D.  Leaf expansion of a Black node runs the HSP piling (one
White reply + paving covers every Black move it does not use); only the remaining "hard" Black
moves become children.  Solved Black nodes go into the canonical transposition table shared
with the iterative-deepening engine.  Certificates use the same format, so checker/check.py is
unchanged.  "Disproved" always means "not provable within this depth bound by this search".
"""
from __future__ import annotations

import os
import pickle
import sys
import time

from game import popcount
from white import WhiteProver

INF = 10 ** 9


_PL = None                  # the board's placements (one board per process; set by PNSProver)
_LAST = [None, None]        # the last (U, live) computed


class Node:
    """`live` (placements still open for Black) is not stored: it is exactly the placements
    inside U (U is their union, and no White stone lies in U), so it is recomputed on use.
    Stored, it was most of a 9 x 9 wall run's memory (hundreds of ints per frontier node)."""
    __slots__ = ("kind", "B", "U", "d", "lb", "pn", "dn", "children", "parent",
                 "b", "w", "piled", "cert", "key", "g", "expanded", "core", "rest")

    def __init__(self, kind, B, U, live, d, lb, parent):
        self.kind, self.B, self.U, self.live, self.d, self.lb = kind, B, U, live, d, lb
        self.parent = parent
        self.pn = self.dn = 1
        self.children = []
        self.b = self.w = None
        self.piled = None
        self.cert = None
        self.key = self.g = None
        self.expanded = False
        self.core = None          # B node: {hard b: UNSAT core}; W node: its b's core
        self.rest = None          # W node (oracle order): replies not yet made children

    @property
    def live(self):
        U = self.U
        if _LAST[0] != U:
            _LAST[0], _LAST[1] = U, [j for j, p in enumerate(_PL) if p & U == p]
        return _LAST[1]

    @live.setter
    def live(self, _):              # Node(...) and checkpoints written before this change
        pass


class PNSProver(WhiteProver):
    def __init__(self, bd, beam=8, timeout=1e18, log=None, kbudget=20000):
        super().__init__(bd, beam=beam, timeout=timeout, log=log)
        global _PL
        _PL = bd.placements
        _LAST[0] = None
        self.kbudget = kbudget
        self.stats.update({"expanded": 0, "kappa_prune": 0, "nodes": 0, "bexp": 0, "widen": 0})
        self.ckpt, self.ckpt_every, self.ckpt_last = None, 600.0, time.time()
        self.stop = False         # set by a SIGTERM handler; honoured at the top of run()'s loop
        self.max_bexp = None      # stop (unsolved) after this many B-expansions (grind job cap)
        self.root_only = None     # the root W node may only play this reply (grind finalize)
        self.root_exclude = ()    # replies the root W node may not play (lost in a grind split)

    # ---- checkpoints (re-entrant runs) --------------------------------------------------------
    def set_checkpoint(self, path: str, every: float = 3600.0, overhead: float = 0.03):
        """Save the whole search (tree, node store, TTs, stats) to `path` every `every` seconds
        and when the run is interrupted; prove() resumes from it if it exists.  The SAT oracle
        is not saved: it is rebuilt fresh (queries carry the whole position as assumptions)."""
        self.ckpt, self.ckpt_max, self.ckpt_overhead = path, every, overhead
        self.ckpt_every = min(every, 600.0)       # first save early; then sized by its cost

    def next_interval(self, save_secs: float) -> float:
        """Seconds to the next save: saving costs about `overhead` of run time (default
        ~3%), never more than `ckpt_max` of work at risk, never under a minute."""
        return max(60.0, min(self.ckpt_max, save_secs / self.ckpt_overhead))

    def save(self, root):
        sys.setrecursionlimit(1000000)
        tmp = f"{self.ckpt}.tmp"
        t0 = time.time()
        with open(tmp, "wb") as fh:
            pickle.dump((root, self.nodes, self.index, self.tt_ok, self.tt_fail, self.xform, self.stats), fh,
                        protocol=pickle.HIGHEST_PROTOCOL)
        os.replace(tmp, self.ckpt)
        self.ckpt_last = time.time()
        self.ckpt_every = self.next_interval(self.ckpt_last - t0)
        if self.log:
            self.log(f"    checkpoint: {os.path.getsize(self.ckpt) / 1e6:.0f} MB in {time.time() - t0:.1f}s, "
                     f"next in {self.ckpt_every:.0f}s")

    def load(self):
        sys.setrecursionlimit(1000000)
        with open(self.ckpt, "rb") as fh:
            root, self.nodes, self.index, self.tt_ok, self.tt_fail, self.xform, self.stats = pickle.load(fh)
        stack = [root]                    # checkpoints from before drop(): prune solved subtrees
        while stack:
            n = stack.pop()
            if n.pn == 0 or n.dn == 0:
                self.drop(n)
            else:
                stack.extend(n.children)
        if self.log:
            self.log(f"    resumed from {self.ckpt}: {self.stats['expanded']} expanded, root pn={root.pn} dn={root.dn}")
        return root

    # ---- node construction ------------------------------------------------------------------
    def new_B(self, B, W, d, lb, parent):
        Bn, U, live = self.normalize(B, W)
        n = Node("B", Bn, U, live, d, lb, parent)
        self.stats["nodes"] += 1
        bd = self.bd
        for j in live:
            if bd.placements[j] & Bn == bd.placements[j]:
                self.set_disproved(n)
                return n
        n.key, n.g = self.canon(Bn, U)
        hit = self.tt_ok.get(n.key)
        if hit is not None:
            self.stats["tt_hits"] += 1
            self.set_proved(n, self.transform(bd.inverse(n.g), hit))
        elif self.tt_fail.get(n.key, -1) >= d or lb > d:
            self.stats["tt_hits"] += 1
            self.set_disproved(n)
        return n

    def new_W(self, B, U, live, b, d, parent, lb=2):
        """lb: proven lower bound on kappa(P+b); 2 for a 'hard' Black move (no single reply
        reaches a paving), 0 when nothing is known (the root of --first)."""
        n = Node("W", B, U, live, d, lb, parent)
        n.b = b
        self.stats["nodes"] += 1
        return n

    @staticmethod
    def drop(n):
        """A solved node keeps only its result: its proof lives in the node store (cert), and
        a disproof needs nothing below it.  Without this the 9 x 9 wall runs grew ~15 KB per
        B-expansion (f2: 4.7 GB at 315 K)."""
        n.children, n.piled, n.rest, n.core = [], None, None, None

    def set_proved(self, n, cert):
        self.drop(n)
        n.pn, n.dn, n.cert = 0, INF, cert
        if n.kind == "B" and n.key is not None:
            self.tt_ok[n.key] = self.transform(n.g, cert)

    def set_disproved(self, n):
        self.drop(n)
        n.pn, n.dn = INF, 0
        if n.kind == "B" and n.key is not None:
            self.tt_fail[n.key] = max(n.d, self.tt_fail.get(n.key, -1))

    # ---- expansion ----------------------------------------------------------------------------
    def expand_B(self, n):
        bd, q = self.bd, self.oracle.kquery
        n.expanded = True
        self.stats["expanded"] += 1
        self.stats["bexp"] += 1
        free = n.U & ~n.B
        cores = {}
        if n.lb == 0:
            r = q(free, n.live, 0)
            if r[0] == "sat":
                return self.set_proved(n, self.leaf(r[2], None, n.live))
        if n.d == 0:
            return self.set_disproved(n)
        stab = self.stabilizer(n.B, n.U)
        reps = {min(bd.perms[g][c] for g in stab) for c in bd.cells(free)}
        order = sorted(reps, key=lambda c: -self.score(n.B, n.live, c))
        piled, hard = {}, []
        G = q(free, n.live, 1) if n.lb <= 1 else ("unsat",)
        if G[0] != "sat":
            hard = order
            if len(G) > 1:
                cores = {b: G[1] for b in order}
        else:
            def pile(ws, prs, pending):
                w = ws[0] if ws else None
                prs = self.prune(prs, w, n.live)
                used = 0
                for x, y in prs:
                    used |= (1 << x) | (1 << y)
                if w is not None:
                    used |= 1 << w
                leaf = self.leaf(prs, w, n.live)
                rest = []
                for c in pending:
                    if used >> c & 1:
                        rest.append(c)
                    else:
                        piled[c] = (w, leaf)
                return rest

            pending = pile(G[1], G[2], order)
            while pending:
                b = pending[0]
                r = q(free & ~(1 << b), n.live, 1)
                if r[0] != "sat":
                    hard.append(b)
                    cores[b] = r[1]
                    pending.pop(0)
                else:
                    pending = pile(r[1], r[2], pending)
        n.piled = piled
        if hard and n.d == 1:
            return self.set_disproved(n)
        # kappa pruning is LAZY: each hard Black move's White node checks kappa(P+b) <= d when
        # PNS first selects it (AND nodes pick min dn, so the most dangerous move goes first).
        if not hard:
            return self.set_proved(n, self.mk(("moves", tuple(sorted(
                (b, w, c) for b, (w, c) in piled.items())))))
        for b in hard:
            c = self.new_W(n.B | (1 << b), n.U, n.live, b, n.d, n)
            c.core = cores.get(b)
            n.children.append(c)

    def expand_W(self, n):
        bd, q = self.bd, self.oracle.kquery
        n.expanded = True
        self.stats["expanded"] += 1
        W = bd.full & ~n.U
        T = 0
        for j in n.live:
            rem = bd.placements[j] & ~n.B
            if rem and rem & (rem - 1) == 0:
                T |= rem
        if popcount(T) >= 2:
            return self.set_disproved(n)
        free = n.U & ~n.B
        if self.wmodel is not None and n.core is not None:
            return self.expand_W_oracle(n, W, T, free)
        lo = n.lb
        if T:
            cands = [T.bit_length() - 1]
            lo = 0
        else:
            k_hat, sols = None, []
            for k in range(lo, n.d + 1):
                r = q(free, n.live, k, self.kbudget)
                if r[0] == "sat":
                    k_hat, sols = k, [r[1]]
                    break
                if r[0] == "unsat" and lo == k:
                    lo = k + 1
            if k_hat is None:
                if lo > n.d:
                    self.stats["kappa_prune"] += 1
                    return self.set_disproved(n)
                k_hat = n.d
                r = q(free, n.live, n.d)          # no budget: decide it
                if r[0] != "sat":
                    self.stats["kappa_prune"] += 1
                    return self.set_disproved(n)
                sols = [r[1]]
            seen = []
            forbid = 0
            while sols and len(seen) < self.beam:
                ws = sorted(sols[-1], key=lambda c: -self.score(n.B, n.live, c))
                for c in ws:
                    if c not in seen:
                        seen.append(c)
                    forbid |= 1 << c
                r = q(free, n.live, k_hat, self.kbudget, forbid=forbid)
                sols = sols + [r[1]] if r[0] == "sat" and r[1] else []
            cands = seen[: self.beam] or [None]     # kappa 0: White may pass (rule R1)
        for w in cands:
            c = self.new_B(n.B, W | (0 if w is None else 1 << w), n.d - 1, max(0, lo - 1), n)
            c.w = w
            n.children.append(c)

    def expand_W_oracle(self, n, W, T, free):
        """Budgeted alternatives: every safe reply is a candidate, in
        oracle order, made children `beam` at a time (the next batch only once all current
        ones are disproved, i.e. Black really wins against each).  A child's initial proof
        number is 1 + its oracle rank, so PNS starts on the oracle's choice and moves to the
        next one as soon as the first one's subtree costs more.  Nothing is dropped:
        unfinished subtrees stay in the tree with their proof numbers."""
        import wfeat
        bd = self.bd
        if T:
            cands = [T.bit_length() - 1]
        else:
            cnt = wfeat.core_counts(bd, n.B, W, free, n.core, n.b)
            cands = self.distinct(n.B, n.U, wfeat.rank(bd, n.B, W, n.b, list(bd.cells(free)), n.live, cnt,
                                                        self.wmodel))
        if n.parent is None and self.root_only is not None:
            cands = [self.root_only]
        if n.parent is None and self.root_exclude:
            cands = [c for c in cands if c not in self.root_exclude]
        cands = [c for c in cands if self.dt_safe(n.B, W, n.live, c)]
        if not cands:
            return self.set_disproved(n)
        n.rest = [(T == 0, r, c) for r, c in enumerate(cands)]
        self.widen(n, W)

    def widen(self, n, W=None):
        if W is None:
            W = self.bd.full & ~n.U
        batch, n.rest = n.rest[: self.beam], n.rest[self.beam:]
        if n.children:
            self.stats["widen"] += 1
        for hard, r, w in batch:
            c = self.new_B(n.B, W | (1 << w), n.d - 1, 1 if hard else 0, n)
            c.w = w
            if c.pn and c.dn:
                c.pn = 1 + r
            n.children.append(c)

    # ---- proof numbers --------------------------------------------------------------------
    def update(self, n):
        if n.pn == 0 or n.dn == 0:
            return
        ch = n.children
        if n.kind == "B":                 # AND over hard Black moves
            pn = min(INF, sum(c.pn for c in ch))
            dn = min(c.dn for c in ch)
            if pn == 0:
                moves = [(b, w, c) for b, (w, c) in n.piled.items()]
                moves += [(c.b, c.cert[0], c.cert[1]) for c in ch]
                return self.set_proved(n, self.mk(("moves", tuple(sorted(moves)))))
            if dn == 0:
                return self.set_disproved(n)
        else:                              # OR over White replies
            if not ch:
                return self.set_disproved(n)
            pn = min(c.pn for c in ch)
            if pn >= INF and n.rest:       # every reply so far loses: widen
                self.widen(n)
                return self.update(n)
            dn = min(INF, sum(c.dn for c in ch) + len(n.rest or ()))
            if pn == 0:
                c = next(c for c in ch if c.pn == 0)
                n.pn, n.dn, n.cert = 0, INF, (c.w, c.cert)
                self.drop(n)
                return
            if dn == 0:
                return self.set_disproved(n)
        n.pn, n.dn = pn, dn

    def select(self, root):
        n = root
        while n.expanded and n.pn and n.dn:
            if n.kind == "W":
                n = min(n.children, key=lambda c: c.pn)
            else:
                n = min(n.children, key=lambda c: c.dn)
        return n

    def run(self, root, every=200):
        """A Timeout (deadline, or stop requested by SIGTERM) is raised only at the top of the
        loop, where the tree is consistent, so it is the only exit that saves."""
        from white import Timeout
        try:
            return self._run(root, every)
        except Timeout:
            if self.ckpt:
                self.save(root)
            raise

    def _run(self, root, every):
        t0 = time.time()
        while root.pn and root.dn:
            if self.max_bexp is not None and self.stats["bexp"] >= self.max_bexp:
                return False
            if self.stop:
                from white import Timeout
                raise Timeout()
            self.check_time()
            if self.ckpt and time.time() - self.ckpt_last > self.ckpt_every:
                self.save(root)
            leaf = self.select(root)
            if leaf.pn == 0 or leaf.dn == 0:       # solved by transposition at creation
                pass
            elif leaf.kind == "B":
                self.expand_B(leaf)
            else:
                self.expand_W(leaf)
            n = leaf if leaf.expanded else leaf.parent
            while n is not None:
                self.update(n)
                n = n.parent
            if self.log and self.stats["expanded"] % every == 0:
                self.log(f"    pn={root.pn} dn={root.dn} expanded={self.stats['expanded']} "
                         f"B-expanded={self.stats['bexp']} widen={self.stats['widen']} "
                         f"sat={self.oracle.calls} {time.time() - t0:.0f}s")
        return root.pn == 0

    # ---- drivers ----------------------------------------------------------------------------
    def prove_first(self, b, d):
        """Black's first move b on the empty board; White to move.  Returns (w, cert) or None."""
        Bn, U, live = self.normalize(1 << b, 0)
        root = self.new_W(Bn, U, live, b, d, None, lb=0)
        return root.cert if self.run(root) else None

    def prove(self, B0, W0, max_depth, min_depth=0):
        for d in range(min_depth, max_depth + 1):
            t0 = time.time()
            if self.ckpt and os.path.exists(self.ckpt):
                root = self.load()
            else:
                root = self.new_B(B0, W0, d, 0, None)
            ok = root.pn == 0 or (root.dn != 0 and self.run(root))
            if self.log:
                self.log(f"depth {d}: {'PROVED' if ok else 'no proof'} ({time.time() - t0:.1f}s, "
                         f"{self.stats['expanded']} expanded, {self.oracle.calls} SAT calls "
                         f"[{self.oracle.summary()}])")
            if ok:
                return root.cert, d
        return None, None
