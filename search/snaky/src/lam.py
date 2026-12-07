"""Lambda-search Black prover with VCF leaves (threat-space search for the weak game).

Two budgets: the threat *level* n and the Black move *depth* (moves before the VCF leaf).

  provB(n, depth)  Black to move.
      level 0: proved iff a VCF exists (src/heur.py; forced, any length <= vcf_depth).
      level n: try Black moves c, best eval first; c is a *level-n threat* if, were White to
               pass, Black would win at level n-1 (the pass child, provB(n-1, depth-1)).
               At most `beam` threats are tried.
  White node after a threat c: zone Z = supp(pass proof) & free (rule R5: a White move
      outside Z leaves the pass proof intact).  Every w in Z needs provB(n, depth-1).

This is Thomsen's lambda-search specialized to the weak game (no defender threats).  Sound:
the export is a snaky-cert-v1 tree checked by checker/check.py.  Incomplete: only threat
moves, beam-limited, depth-limited.
"""
from __future__ import annotations

import time

from heur import VCF, Game, cert_shell, emit_vcf, vcf_support


class Timeout(Exception):
    pass


class Lam:
    def __init__(self, g: Game, vcf_depth=10, vcf_nodes=20000, beam=12, timeout=1e18):
        self.g = g
        self.vcf_depth = vcf_depth
        self.vcf_nodes = vcf_nodes
        self.beam = beam
        self.deadline = time.time() + timeout
        self.fail = {}       # (B, W, n) -> largest depth that failed
        self.ok = {}         # (B, W) -> (n, depth, proof)
        self.supp_memo = {}
        self.stats = {"provB": 0, "vcf_calls": 0}

    def vcf(self):
        self.stats["vcf_calls"] += 1
        return VCF(self.g, self.vcf_nodes).solve(self.vcf_depth)

    def supp(self, p):
        """Cells the certificate of proof p mentions (checker/check.py's supp)."""
        k = id(p)
        if k in self.supp_memo:
            return self.supp_memo[k][1]
        if p[0] == "vcf":
            s = vcf_support(self.g, p[1])
        else:
            _, c, Z, replies, pp = p
            s = {c} | set(Z) | self.supp(pp)
            for _, sub in replies:
                s |= self.supp(sub)
        self.supp_memo[k] = (p, s)      # keep p alive so id() stays unique
        return s

    def solve(self, n, depth):
        """provB from the current position; on Timeout, restore the position and return None."""
        h = len(self.g.hist)
        try:
            return self.provB(n, depth)
        except Timeout:
            while len(self.g.hist) > h:
                self.g.undo()
            return None

    def provB(self, n, depth):
        if time.time() > self.deadline:
            raise Timeout()
        g = self.g
        hit = self.ok.get((g.B, g.W))
        if hit is not None and hit[0] <= n and hit[1] <= depth:
            return hit[2]
        if self.fail.get((g.B, g.W, n), -1) >= depth:
            return None
        self.stats["provB"] += 1
        r = self._provB(n, depth)
        if r is None:
            self.fail[(g.B, g.W, n)] = depth
        else:
            self.ok[(g.B, g.W)] = (n, depth, r)
        return r

    def _provB(self, n, depth):
        g = self.g
        line = self.vcf()
        if line is not None:
            return ("vcf", line)
        if n <= 0 or depth <= 0:
            return None
        ev = g.eval_cells(8.0)
        tried = 0
        for c in sorted(ev, key=lambda c: -ev[c]):
            if tried >= self.beam:
                break
            g.play(c, 1)
            pp = self.provB(n - 1, depth - 1)        # pass child: Black moves again
            if pp is None:
                g.undo()
                continue
            tried += 1
            r = self.provW(n, depth, pp)
            g.undo()
            if r is not None:
                return ("move", c) + r
        return None

    def provW(self, n, depth, pp):
        g = self.g
        Z = sorted(c for c in self.supp(pp) if g.free(c))
        hsp = g.eval_cells(16.0)
        replies = []
        for w in sorted(Z, key=lambda c: -hsp.get(c, 0)):
            g.play(w, 2)
            r = self.provB(n, depth - 1)
            g.undo()
            if r is None:
                return None
            replies.append((w, r))
        return (Z, replies, pp)

    def prove(self, max_n, max_depth):
        """Iterative deepening on depth, then level.  Returns ((n, depth), proof) or None."""
        for depth in range(0, max_depth + 1):
            for n in range(0, min(max_n, depth) + 1):
                r = self.provB(n, depth)
                if r is not None:
                    return (n, depth), r
        return None

    def cert(self, proof):
        """snaky-cert-v1 for a proof from the current position of self.g (Black to move)."""
        g = self.g
        nodes = []
        memo = {}

        def add(node):
            nodes.append(node)
            return len(nodes) - 1

        def emit(p):
            k = (id(p), g.B, g.W)
            if k in memo:
                return memo[k]
            if p[0] == "vcf":
                r = emit_vcf(g, p[1], add)
            else:
                _, c, Z, replies, pp = p
                g.play(c, 1)
                pass_id = emit(pp)
                rs = []
                for w, sub in replies:
                    g.play(w, 2)
                    rs.append([w, emit(sub)])
                    g.undo()
                g.undo()
                wn = add({"zone": list(Z), "replies": rs, "pass": pass_id})
                r = add({"play": c, "next": wn})
            memo[k] = r
            return r

        root = emit(proof)
        return cert_shell(g, root, nodes)
