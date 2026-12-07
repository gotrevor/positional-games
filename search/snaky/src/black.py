"""Black-win prover: threat-ordered AND/OR search with relevance zones and transpositions.

  provB(P, k)  Black to move, Black must win within k more Black moves.
     - immediate completion if some live placement misses exactly one free cell;
     - lower bound: if every live placement misses more than k cells, fail;
     - Black candidates ordered by threat weight (sum of 8^black-count over live placements
       through the cell); a forced block is tried first when White has... (no White threats:
       weak game, so Black never defends).
  provW(Q, k)  White to move.
     - first prove the PASS child provB(Q, k) (Black moves twice).  If even that fails, fail
       (monotonicity: a White stone never helps Black).
     - zone Z = supp(pass proof) & free.  White moves outside Z are answered by the pass proof
       (rule R5), so only w in Z (orbit reps under the stabilizer) get children.
  Iterative deepening on k; transposition table keyed on the canonical exact position.

This is a deliberately simple first version (no proof-number search yet).  The PNS /
threat-space search used on real Snaky boards is in src/pns.py and the Rust core.
"""
from __future__ import annotations

import time

from game import Board, popcount


class Timeout(Exception):
    pass


class BlackProver:
    def __init__(self, bd: Board, timeout: float = 1e18, log=None):
        self.bd = bd
        self.deadline = time.time() + timeout
        self.log = log
        self.nodes = []
        self.index = {}
        self.supp = []
        self.tt_ok = {}      # (canonical key) -> (node id canonical frame, moves used)
        self.tt_fail = {}    # canonical key -> largest k that failed
        self.xform = {}
        self.stats = {"nodes": 0}

    def mk(self, t, supp):
        i = self.index.get(t)
        if i is None:
            i = len(self.nodes)
            self.nodes.append(t)
            self.supp.append(supp)
            self.index[t] = i
        return i

    def transform(self, g, nid):
        if g == 0:
            return nid
        k = (g, nid)
        if k in self.xform:
            return self.xform[k]
        perm = self.bd.perms[g]
        t = self.nodes[nid]
        if t[0] == "play":
            nt = ("play", perm[t[1]], self.transform(g, t[2]))
        elif t[0] == "won":
            nt = ("won", self.bd.apply(g, t[1]))
        else:
            nt = ("zone", self.bd.apply(g, t[1]),
                  tuple(sorted((perm[w], self.transform(g, c)) for w, c in t[2])),
                  None if t[3] is None else self.transform(g, t[3]))
        r = self.mk(nt, self.bd.apply(g, self.supp[nid]))
        self.xform[k] = r
        return r

    def canon(self, B, W):
        best = None
        for g in range(len(self.bd.perms)):
            k = (self.bd.apply(g, B), self.bd.apply(g, W))
            if best is None or k < best[0]:
                best = (k, g)
        return best

    def stab(self, B, W):
        return [g for g in range(len(self.bd.perms))
                if self.bd.apply(g, B) == B and self.bd.apply(g, W) == W]

    def check_time(self):
        if time.time() > self.deadline:
            raise Timeout()

    # ---- search ---------------------------------------------------------------------------
    def provB(self, B, W, k):
        self.check_time()
        self.stats["nodes"] += 1
        key, g = self.canon(B, W)
        hit = self.tt_ok.get(key)
        if hit is not None and hit[1] <= k:
            return self.transform(self.bd.inverse(g), hit[0]), hit[1]
        if self.tt_fail.get(key, 0) >= k:
            return None
        r = self._provB(B, W, k)
        if r is None:
            self.tt_fail[key] = max(k, self.tt_fail.get(key, 0))
        else:
            self.tt_ok[key] = (self.transform(g, r[0]), r[1])
        return r

    def _provB(self, B, W, k):
        bd = self.bd
        if k <= 0:
            return None
        best_need = 99
        weight = {}
        for p in bd.placements:
            if p & W:
                continue
            rem = p & ~B
            need = popcount(rem)
            if need == 1:
                won = self.mk(("won", p), p)
                return self.mk(("play", rem.bit_length() - 1, won), p), 1
            best_need = min(best_need, need)
            if need <= k:
                wt = 1 << (3 * (len(bd.shape) - need))
                for c in bd.cells(rem):
                    weight[c] = weight.get(c, 0) + wt
        if best_need > k:
            return None
        st = self.stab(B, W)
        reps = {}
        for c, wt in weight.items():
            r = min(bd.perms[g][c] for g in st)
            reps[r] = max(reps.get(r, 0), wt)
        for b in sorted(reps, key=lambda c: -reps[c]):
            r = self.provW(B | (1 << b), W, k - 1)
            if r is not None:
                nid, used = r
                return self.mk(("play", b, nid), self.supp[nid] | (1 << b)), used + 1
        return None

    def provW(self, B, W, k):
        """White to move; Black has k moves left after White's reply."""
        bd = self.bd
        free = bd.full & ~B & ~W
        if not free:
            return None
        p = self.provB(B, W, k)            # pass child
        if p is None:
            return None
        pid, used = p
        Z = self.supp[pid] & free
        supp = self.supp[pid] | Z
        st = self.stab(B, W)
        reps = []
        for c in bd.cells(Z):                 # orbit reps chosen INSIDE Z
            if not any(bd.perms[g][c] in reps for g in st):
                reps.append(c)
        replies = []
        for w in reps:
            r = self.provB(B, W | (1 << w), k)
            if r is None:
                return None
            replies.append((w, r[0]))
            supp |= self.supp[r[0]]
            used = max(used, r[1])
        nid = self.mk(("zone", Z, tuple(sorted(replies)), pid), supp)
        return nid, used

    def prove(self, B0, W0, max_moves):
        for k in range(1, max_moves + 1):
            t0 = time.time()
            r = self.provB(B0, W0, k)
            if self.log:
                self.log(f"k={k}: {'PROVED' if r else 'no win'} ({time.time() - t0:.1f}s, "
                         f"{self.stats['nodes']} nodes)")
            if r is not None:
                return r
        return None

    def export(self, root, B0, W0):
        order, out = {}, []
        bd = self.bd

        def visit(i):
            if i in order:
                return order[i]
            t = self.nodes[i]
            if t[0] == "play":
                node = {"play": t[1], "next": visit(t[2])}
            elif t[0] == "won":
                node = {"won": bd.cells(t[1])}
            else:
                node = {"zone": bd.cells(t[1]), "replies": [[w, visit(c)] for w, c in t[2]],
                        "pass": None if t[3] is None else visit(t[3])}
            order[i] = len(out)
            out.append(node)
            return order[i]

        import sys
        sys.setrecursionlimit(100000)
        r = visit(root)
        return {"format": "snaky-cert-v1", "claim": "black",
                "rows": bd.R, "cols": bd.C, "shape": [list(p) for p in bd.shape],
                "black": bd.cells(B0), "white": bd.cells(W0), "root": r, "nodes": out}
