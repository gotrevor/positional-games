"""White-win prover (HSP style): a tree of White replies whose leaves are PAVINGS.

A paving at a position (Black to move) is a set of disjoint pairs of free cells such that every
live placement (no White stone in it) contains both cells of some pair.  White then answers each
Black move inside a pair with its partner and wins.

Search (iterative deepening on d = number of White replies before the paving leaves):

  solveB(P, d)   Black to move
    1. paving at P?                                   -> leaf
    2. Phase 1 (HSP "piling"): for each relevant Black move b (orbit reps under the position's
       stabilizer) ask SAT for "one White reply w (or pass) + paving at P+b+w".  A paving found
       for b also serves every b' that is neither w nor a paired cell, so one SAT call usually
       covers many Black moves at once.
    3. Phase 2: for the Black moves left over, recurse: solveW(P+b, d) tries the White replies
       suggested by the UNSAT core of the Phase-1 query (beam K), then solveB(P+b+w, d-1).

Positions are kept NORMALIZED: cells lying in no live placement are treated as White (they are
irrelevant to both players).  The transposition table is keyed on the canonical normalized
position under the board's symmetry group.  Certificates are emitted as a node DAG.
"""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

from game import Board, popcount


class Timeout(Exception):
    pass


class PavingOracle:
    """One static CNF per board; positions are passed as assumptions (incremental CaDiCaL)."""

    KMAX = 12          # largest White-stone bound the totalizer supports

    def __init__(self, bd: Board, solver: str = "cadical195", reset: int = 0):
        """reset > 0: rebuild the solver every `reset` calls, dropping its learned clauses
        (CaDiCaL's memory grows to ~0.6 GB after ~13K calls on 9x9)."""
        from pysat.card import ITotalizer
        self.bd = bd
        self.name, self.reset = solver, reset
        N = bd.N
        self.g = [1 + i for i in range(N)]            # cell is free (assumed)
        self.f = [1 + N + i for i in range(N)]        # cell available for pairing
        self.wv = [1 + 2 * N + i for i in range(N)]   # White puts a stone here
        self.a = [1 + 3 * N + i for i in range(N)]    # White MAY use this cell (assumed)
        top = 4 * N
        self.l = []
        for _ in bd.placements:
            top += 1
            self.l.append(top)
        pairs = {}
        for p in bd.placements:
            cs = bd.cells(p)
            for x in range(len(cs)):
                for y in range(x + 1, len(cs)):
                    key = (cs[x], cs[y])
                    if key not in pairs:
                        top += 1
                        pairs[key] = top
        self.pairs = pairs
        cl = []
        for i in range(N):
            cl += [[-self.f[i], self.g[i]], [-self.wv[i], self.g[i]],
                   [-self.wv[i], -self.f[i]], [-self.wv[i], self.a[i]]]
        inc = [[] for _ in range(N)]
        for (u, v), x in pairs.items():
            cl += [[-x, self.f[u]], [-x, self.f[v]]]
            inc[u].append(x)
            inc[v].append(x)
        for i in range(N):
            if len(inc[i]) > 1:
                enc = CardEnc.atmost(inc[i], 1, top_id=top, encoding=EncType.seqcounter)
                top = max(top, enc.nv)
                cl += enc.clauses
        self.kmax = min(self.KMAX, N)
        tot = ITotalizer(lits=self.wv, ubound=self.kmax, top_id=top)
        top = max(top, tot.top_id)
        cl += tot.cnf.clauses
        self.rhs = tot.rhs                            # -rhs[k]  <=>  at most k White stones
        for j, p in enumerate(bd.placements):
            cs = bd.cells(p)
            c = [-self.l[j]] + [self.wv[i] for i in cs]
            c += [pairs[(cs[x], cs[y])] for x in range(len(cs)) for y in range(x + 1, len(cs))]
            cl.append(c)
        self.clauses = cl
        self.solver = Solver(name=solver, bootstrap_with=cl)
        self.calls = 0
        self.time = {}
        # SNAKY_SAT_TRACE=FILE: one TSV line per call (call, free cells, live placements, k, result,
        # seconds, conflicts, then free / forbid / live-placement masks in hex for replay) - to tell
        # harder instances from a slower solver state
        tr = os.environ.get("SNAKY_SAT_TRACE")
        self.trace = open(tr, "w", buffering=1) if tr else None
        self.conf0 = 0
        self.l_index = {v: j for j, v in enumerate(self.l)}

    def kquery(self, free: int, live_idx, k: int, budget: int = 0, forbid: int = 0):
        """At most k White stones (on free cells not in `forbid`) + a paving of the rest.
        Returns ("sat", [white cells], pairs) | ("unsat", core placement indices) | ("unknown", []).
        budget > 0 caps CaDiCaL conflicts; "unknown" never certifies anything."""
        self.calls += 1
        if self.reset and self.calls % self.reset == 0:
            self.solver.delete()
            self.solver = Solver(name=self.name, bootstrap_with=self.clauses)
        t0 = time.time()
        N = self.bd.N
        assum = [self.g[i] if free >> i & 1 else -self.g[i] for i in range(N)]
        assum += [-self.a[i] if forbid >> i & 1 else self.a[i] for i in range(N)]
        if k < self.kmax:
            assum.append(-self.rhs[k])
        assum += [self.l[j] for j in live_idx]
        if budget:
            self.solver.conf_budget(budget)
            r = self.solver.solve_limited(assumptions=assum)
        else:
            r = self.solver.solve(assumptions=assum)
        kind = {True: "sat", False: "unsat", None: "unknown"}[r]
        st = self.time.setdefault(kind, [0, 0.0])
        st[0] += 1
        st[1] += time.time() - t0
        if self.trace is not None:
            conf = self.solver.accum_stats().get("conflicts", 0)
            if conf < self.conf0:          # solver was rebuilt (reset)
                self.conf0 = 0
            lm = 0
            for j in live_idx:
                lm |= 1 << j
            self.trace.write(f"{self.calls}\t{popcount(free)}\t{len(live_idx)}\t{k}\t{kind}\t"
                             f"{time.time() - t0:.6f}\t{conf - self.conf0}\t{free:x}\t{forbid:x}\t{lm:x}\n")
            self.conf0 = conf
        if r is True:
            model = self.solver.get_model()
            mset = set(x for x in model if x > 0)
            ws = [i for i in range(N) if self.wv[i] in mset]
            prs = [key for key, v in self.pairs.items() if v in mset]
            return ("sat", ws, prs)
        if r is None:
            return ("unknown", [])
        core = self.solver.get_core() or []
        return ("unsat", [self.l_index[x] for x in core if x in self.l_index])

    def query(self, free: int, live_idx, allow_w: bool, budget: int = 0):
        """Compatibility: one White reply (allow_w) or none, plus a paving."""
        r = self.kquery(free, live_idx, 1 if allow_w else 0, budget)
        if r[0] == "sat":
            return ("sat", r[1][0] if r[1] else None, r[2])
        return r

    def kappa(self, free: int, live_idx, lo: int = 0, hi: int = None, budget: int = 0):
        """Least k with a k-stone paving, searched upward from lo.  Returns (k, ws, pairs, exact)
        or (None, ...) if none up to hi.  exact=False if some smaller k came back 'unknown'."""
        hi = self.kmax if hi is None else min(hi, self.kmax)
        exact = True
        for k in range(lo, hi + 1):
            r = self.kquery(free, live_idx, k, budget)
            if r[0] == "sat":
                return k, r[1], r[2], exact
            if r[0] == "unknown":
                exact = False
        return None, [], [], exact

    def summary(self):
        return " ".join(f"{k}:{n}/{t:.1f}s" for k, (n, t) in sorted(self.time.items()))


class WhiteProver:
    def __init__(self, bd: Board, beam: int = 6, timeout: float = 1e18, log=None, budget: int = 0,
                 sat_reset: int = 0):
        self.bd = bd
        self.budget = budget
        self.oracle = PavingOracle(bd, reset=sat_reset)
        self.beam = beam
        self.wide, self.wide_levels, self.root_d = beam, 0, 0   # see set_wide
        self.zone, self.zone_beam = None, beam                   # see set_zone
        self.value = None                                        # see set_value
        self.lost, self.lost_pool = None, 0                      # see set_lost
        self.audit, self.audit_dump = 0, None                    # see set_audit
        self.mix = 0                                             # see set_mix
        self.wmodel = None                                       # see set_oracle
        self.policy = 0                                          # see set_policy
        self.plan_d, self.tasks = None, None                     # see set_plan
        self.deadline = time.time() + timeout
        self.log = log
        self.nodes = []          # node tuples; child references are node ids
        self.index = {}
        self.tt_ok = {}          # canonical key -> node id in canonical frame
        self.tt_fail = {}        # canonical key -> deepest failed d
        self.xform = {}          # (g, id) -> id
        self.stats = {"bnodes": 0, "tt_hits": 0, "leaves": 0}
        self.report_file, self.report_plies, self.report = None, 0, {}   # see set_report
        self.path, self.report_next, self.report_status = [], 0.0, "running"
        self.last, self.last_iter = {}, None

    # ---- node store -----------------------------------------------------------------------
    def mk(self, t):
        i = self.index.get(t)
        if i is None:
            i = len(self.nodes)
            self.nodes.append(t)
            self.index[t] = i
        return i

    def transform(self, g: int, nid: int) -> int:
        """Node nid with board symmetry g applied, as a VIEW node ("xf", g, n) resolved only by
        export().  (Copying the subtree on every symmetric transposition hit filled the node
        store: 85% of 786K nodes after 9 min of 9x9 e5.)  Views stay one level deep."""
        if g == 0:
            return nid
        t = self.nodes[nid]
        if t[0] == "xf":
            g, nid = self.compose(g, t[1]), t[2]
            if g == 0:
                return nid
        return self.mk(("xf", g, nid))

    def compose(self, g: int, h: int) -> int:
        """Index of the symmetry "h, then g"."""
        k = (g, h)
        r = self.xform.get(k)
        if r is None:
            pg, ph = self.bd.perms[g], self.bd.perms[h]
            r = self.bd.perms.index([pg[ph[c]] for c in range(self.bd.N)])
            self.xform[k] = r
        return r

    # ---- position helpers -----------------------------------------------------------------
    def normalize(self, B: int, W: int):
        bd = self.bd
        live = [j for j, p in enumerate(bd.placements) if not p & W]
        U = 0
        for j in live:
            U |= bd.placements[j]
        return B & U, U, live

    def canon(self, Bn: int, U: int):
        best = None
        for g in range(len(self.bd.perms)):
            k = (self.bd.apply(g, U), self.bd.apply(g, Bn))
            if best is None or k < best[0]:
                best = (k, g)
        return best

    def stabilizer(self, Bn: int, U: int):
        return [g for g in range(len(self.bd.perms))
                if self.bd.apply(g, U) == U and self.bd.apply(g, Bn) == Bn]

    def distinct(self, B: int, U: int, cands):
        """cands with symmetric duplicates dropped (first of each orbit under the position's
        stabilizer kept), so the beam holds k different replies.  Before this, Black e5 on 9 x 9
        spent the root beam of 6 on e4 d5 e6 f5 (one reply) and d4 f4 (another)."""
        stab = self.stabilizer(B, U)
        if len(stab) == 1:
            return cands
        seen, out = set(), []
        for c in cands:
            o = min(self.bd.perms[g][c] for g in stab)
            if o not in seen:
                seen.add(o)
                out.append(c)
        return out

    def score(self, Bn: int, live, c: int) -> int:
        bd = self.bd
        s = 0
        for j in bd.cell_pl[c]:
            p = bd.placements[j]
            s += 1 << (3 * popcount(p & Bn))
        return s

    def prune(self, pairs, w, live):
        """Drop pairs not needed to cover the live placements (keeps more cells unused)."""
        bd = self.bd
        livemasks = [bd.placements[j] for j in live
                     if w is None or not bd.placements[j] >> w & 1]
        pm = [(1 << a) | (1 << b) for a, b in pairs]
        cnt = [sum(1 for m in pm if m & p == m) for p in livemasks]
        keep = [True] * len(pm)
        for i, m in enumerate(pm):
            idx = [j for j, p in enumerate(livemasks) if m & p == m]
            if all(cnt[j] >= 2 for j in idx):
                keep[i] = False
                for j in idx:
                    cnt[j] -= 1
        return tuple(sorted(pr for pr, k in zip(pairs, keep) if k))

    def set_zone(self, level: int, depth: int, secs: float, beam: int):
        """Threat zones: at an unforced White node, ask the Rust lambda core whether Black wins
        if White passes; if so, White's candidates are the free cells of that proof's support."""
        self.zone = (level, depth, secs)
        self.zone_beam = beam
        self.zone_exe = os.environ.get("SNAKY_CORE") or os.path.join(
            os.path.dirname(os.path.realpath(__file__)), "..", "core", "target", "release", "snaky-core")
        self.zone_shape = ";".join(f"{x},{y}" for x, y in self.bd.shape)
        self.zone_tmp = tempfile.mkdtemp(prefix="snaky-zone-")

    def threat_zone(self, B: int, W: int):
        """Support (bitmask) of a Black win from (B, W) with Black to move, or None."""
        bd = self.bd
        level, depth, secs = self.zone
        out = os.path.join(self.zone_tmp, "z.json")
        self.stats["zone_calls"] = self.stats.get("zone_calls", 0) + 1
        t0 = time.time()
        p = subprocess.run([self.zone_exe, "lam", str(bd.R), str(bd.C), "--shape", self.zone_shape,
                            "--black", ",".join(map(str, bd.cells(B))),
                            "--white", ",".join(map(str, bd.cells(W))),
                            "--level", str(level), "--depth", str(depth), "--timeout", str(secs),
                            "--tt-bits", "18", "--out", out], capture_output=True, text=True)
        self.stats["zone_time"] = self.stats.get("zone_time", 0.0) + time.time() - t0
        if p.returncode != 0:
            return None
        with open(out) as fh:
            c = json.load(fh)
        S, seen, st = 0, set(), [c["root"]]
        while st:
            i = st.pop()
            if i in seen:
                continue
            seen.add(i)
            n = c["nodes"][i]
            if "play" in n:
                S |= 1 << n["play"]
                st.append(n["next"])
            elif "won" in n:
                for x in n["won"]:
                    S |= 1 << x
            else:
                for x in n["zone"]:
                    S |= 1 << x
                st.extend(ch for _, ch in n["replies"])
        self.stats["zone_hits"] = self.stats.get("zone_hits", 0) + 1
        return S

    def set_value(self, model: str, pool: int):
        """Order White's candidates (the first `pool` by core count) by the value net's
        P(Black proves a win) after each reply, lowest first.  The net (src/value.py) runs as a
        persistent subprocess so this process needs no torch."""
        here = os.path.dirname(os.path.realpath(__file__))
        self.value = subprocess.Popen([os.path.join(here, "value.py"), "serve", "--model", model,
                                       "--n", str(self.bd.C)],
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.value_pool = pool

    def vrank(self, B: int, W: int, cands):
        bd = self.bd
        if len(cands) < 2:
            return cands
        Bc, Wc = bd.cells(B), bd.cells(W)
        self.value.stdin.write(json.dumps([[Bc, Wc + [w]] for w in cands]) + "\n")
        self.value.stdin.flush()
        p = json.loads(self.value.stdout.readline())
        self.stats["value_calls"] = self.stats.get("value_calls", 0) + 1
        return [c for _, _, c in sorted(zip(p, range(len(cands)), cands))]

    def set_lost(self, fn, pool: int = 24):
        """fn(B, W) -> True when Black, to move at (B, W), is known to win (a fitted Black card).
        At unforced White nodes the first `pool` candidates are screened with it before the
        beam cut, so the beam holds replies not already known lost.  Search order only: every
        certificate still goes through the checker."""
        self.lost, self.lost_pool = fn, pool

    def set_audit(self, depth: int):
        """Beam audit: at an unforced White node with d <= depth where every beam candidate
        failed, try every remaining candidate (full width, same order) and record the rank of
        the first winner in stats["audit"] (or "none").  A winner found there is used, so the
        search is sound but wider than the plain beam; the record measures how often the beam
        cut, not the depth, killed a node."""
        self.audit = depth

    def set_oracle(self, path: str):
        """Order White's candidates (every free cell) by a learned linear score over
        src/wfeat.py features (the model is a JSON of weights; not included).  Search order only."""
        import wfeat
        m = json.load(open(path))
        assert m["names"] == wfeat.NAMES, "model features differ from src/wfeat.py"
        self.wmodel = m["w"]

    POLICY_D = 1000

    def set_policy(self, look: int):
        """Policy proof: at every White node White plays
        ONE reply.  The first of the order's top `beam` replies whose child the ordinary search
        proves within `look` more Black moves closes the line; otherwise the order's first reply
        and the walk goes on, falling back to the next of the beam only if that line fails below
        (2026-10-09: b1 at look 2 failed one-pass on 2 double threats in 91 White nodes).
        No iterative deepening.  Policy nodes run at d >= POLICY_D."""
        self.policy = look

    def set_plan(self, split: int):
        """Grind planning: policy White nodes `split` Black levels below the
        root are not searched but recorded in self.tasks as independent jobs, and answered
        with a placeholder ("pending",) node.  A planning prover's tree is never exported."""
        self.plan_d, self.tasks = self.POLICY_D + 100 - split, {}

    def tt_lookup(self, B: int, W: int):
        """A proved Black-to-move position from the TT (actual frame), or None."""
        Bn, U, live = self.normalize(B, W)
        key, g = self.canon(Bn, U)
        hit = self.tt_ok.get(key)
        return None if hit is None else self.transform(self.bd.inverse(g), hit)

    def import_cert(self, cert):
        """Load a checked White certificate (Black to move at its root) into the node store and
        the TT, so a later search reuses it as a proved position.  Returns the root node id."""
        ids = []
        for n in cert["nodes"]:           # export() writes children before parents
            if "pave" in n:
                ids.append(self.mk(("pave", tuple(sorted(tuple(p) for p in n["pave"])))))
            else:
                ids.append(self.mk(("moves", tuple(sorted((b, w, ids[c]) for b, w, c in n["moves"])))))
        B = sum(1 << c for c in cert["black"])
        W = sum(1 << c for c in cert["white"])
        Bn, U, live = self.normalize(B, W)
        key, g = self.canon(Bn, U)
        root = ids[cert["root"]]
        self.tt_ok[key] = self.transform(g, root)
        return root

    def dt_safe(self, B: int, W: int, live, c: int) -> bool:
        """After White c, no single Black move makes a double threat (two live placements each
        one cell short, on different cells).  A reply that fails this loses outright; the
        b1 policy build failed only this way (2 double threats in 91 White nodes)."""
        bd = self.bd
        W2 = W | (1 << c)
        need = {}                       # Black cell x -> the cells x would leave as threats
        for j in live:
            p = bd.placements[j]
            if p & W2:
                continue
            rem = p & ~B
            if popcount(rem) == 2:
                lo = rem & -rem
                x, y = lo.bit_length() - 1, (rem ^ lo).bit_length() - 1
                for u, v in ((x, y), (y, x)):
                    t = need.setdefault(u, set())
                    t.add(v)
                    if len(t) >= 2:
                        return False
        return True

    def policy_reply(self, B, U, live, d, core, b):
        bd = self.bd
        W = bd.full & ~U
        T = 0
        for j in live:
            rem = bd.placements[j] & ~B
            if rem and rem & (rem - 1) == 0:
                T |= rem
        if popcount(T) >= 2:
            self.stats["fail_double_threat"] = self.stats.get("fail_double_threat", 0) + 1
            return None
        if T:
            cands = [T.bit_length() - 1]
        else:
            import wfeat
            free = U & ~B
            cnt = wfeat.core_counts(bd, B, W, free, core, b)
            if self.wmodel is not None:
                cands = self.distinct(B, U, wfeat.rank(bd, B, W, b, list(bd.cells(free)), live, cnt, self.wmodel))
            else:
                cands = self.distinct(B, U, sorted(cnt, key=lambda c: (-cnt[c], -self.score(B, live, c))))
        safe = [c for c in cands if self.dt_safe(B, W, live, c)]
        self.stats["policy_dt_cut"] = self.stats.get("policy_dt_cut", 0) + (cands[0] not in safe)
        if not safe:
            self.stats["fail_double_threat"] = self.stats.get("fail_double_threat", 0) + 1
            return None
        cands = safe
        n = self.stats["policy_w"] = self.stats.get("policy_w", 0) + 1
        if self.log and n % 25 == 0:
            self.log(f"  policy: {n} White nodes, {self.stats['bnodes']} B-nodes, {self.stats.get('policy_closed', 0)} "
                     f"closed by the shallow search, {self.stats.get('policy_backtrack', 0)} backtracks, "
                     f"{self.stats.get('policy_dt_cut', 0)} first picks cut by dt_safe, "
                     f"{self.stats.get('fail_double_threat', 0)} double threats, {self.oracle.calls} SAT calls")
        for c in cands[: self.beam]:          # already proved (an imported grind task)
            cid = self.tt_lookup(B, W | (1 << c))
            if cid is not None:
                return (c, cid)
        if d == self.plan_d:
            key = self.canon(B, U)[0]
            self.tasks.setdefault(key, {"B": B, "W": W, "b": b, "core": list(core), "d": d})
            return (cands[0], self.mk(("pending",)))
        for c in cands[: self.beam]:
            self.path.append(c)
            cid = self.solveB(B, W | (1 << c), self.policy, skip0=True)
            self.path.pop()
            if cid is not None:
                self.stats["policy_closed"] = self.stats.get("policy_closed", 0) + 1
                return (c, cid)
        # no shallow close: walk on with the first reply; if that line fails somewhere below
        # (a double threat the policy walked into), the next of the beam, and so on
        for rank, c in enumerate(cands[: self.beam]):
            self.path.append(c)
            cid = self.solveB(B, W | (1 << c), d - 1, skip0=True)
            self.path.pop()
            if cid is not None:
                if rank:
                    self.stats["policy_backtrack"] = self.stats.get("policy_backtrack", 0) + 1
                return (c, cid)
        return None

    def set_mix(self, k: int):
        """Mixed beam: k of the beam's slots go to the best replies by live threat score (sum of
        8^black over live placements through the cell), the rest to the core order's first.
        Measured 2026-10-09: at 1,161 wall nodes where the core-order beam failed and a later
        reply won, the threat score ranked that reply first 51% of the time, in its top 6 95%."""
        self.mix = k

    def tscore(self, B: int, live, c: int) -> int:
        bd = self.bd
        s = 0
        for j in bd.cell_pl[c]:
            if j in live:
                s += 1 << (3 * popcount(bd.placements[j] & B))
        return s

    def set_audit_dump(self, path: str):
        """Append one JSON line per audit rescue: the White-to-move position (B after Black's move
        b, W), b, the rescuing reply w, its rank in the full order, d, and the full order itself.
        The fair test set for a White move oracle (the current order ranked w past the beam)."""
        self.audit_dump = open(path, "a")

    def set_wide(self, k: int, levels: int):
        """White nodes within `levels` White moves of the root use beam k (others self.beam).
        Measured from the depth bound of the current iteration (self.root_d)."""
        self.wide, self.wide_levels = k, levels

    def set_report(self, path: str, plies: int, every: float = 60.0):
        """Partial results for a person to look at: every position within `plies` moves of the
        search root (the moves so far are the record's key), with the status of each move
        tried there, rewritten to `path` every `every` seconds and after each depth."""
        self.report_file, self.report_plies, self.report_every = path, plies, every

    def begin_iter(self, d: int):
        """A new iterative-deepening pass at depth bound d.  The finished pass's report is kept
        whole as "last" (the current one fills in as the search goes)."""
        if self.report and self.root_d != d:
            self.last, self.last_iter = self.report, self.root_d
        self.report = {}
        self.root_d = d

    def rec(self, side: str, d: int, **kw):
        if self.report_file is None or len(self.path) > self.report_plies:
            return None
        r = {"side": side, "iter": self.root_d, "d": d, **kw}
        self.report[" ".join(self.bd.name(c) for c in self.path)] = r
        return r

    def write_report(self):
        if self.report_file is None:
            return
        self.report_next = time.time() + self.report_every
        out = {"format": "snaky-white-report-v1", "rows": self.bd.R, "cols": self.bd.C,
               "time": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "status": self.report_status,
               "iter": self.root_d, "bnodes": self.stats["bnodes"],
               "nodes": dict(sorted(self.report.items(), key=lambda kv: (len(kv[0].split()), kv[0]))),
               "last_iter": self.last_iter,
               "last": dict(sorted(self.last.items(), key=lambda kv: (len(kv[0].split()), kv[0])))}
        tmp = self.report_file + ".tmp"
        with open(tmp, "w") as fh:
            json.dump(out, fh, indent=0)
        os.replace(tmp, self.report_file)

    def check_time(self):
        if time.time() > self.deadline:
            raise Timeout()
        if self.report_file is not None and time.time() >= self.report_next:
            self.write_report()

    # ---- search ---------------------------------------------------------------------------
    def solveB(self, B: int, W: int, d: int, skip0: bool = False):
        """Black to move.  Returns a node id (actual frame) or None.
        skip0: caller knows there is no paving at this position (Phase 0 would be UNSAT)."""
        self.check_time()
        self.stats["bnodes"] += 1
        bd = self.bd
        Bn, U, live = self.normalize(B, W)
        (key, g) = self.canon(Bn, U)
        hit = self.tt_ok.get(key)
        if hit is not None:
            self.stats["tt_hits"] += 1
            return self.transform(bd.inverse(g), hit)
        if self.tt_fail.get(key, -1) >= d:
            self.stats["tt_hits"] += 1
            return None
        res = self._solveB(Bn, U, live, d, skip0)
        if res is None:
            self.tt_fail[key] = max(d, self.tt_fail.get(key, -1))
        else:
            self.tt_ok[key] = self.transform(g, res)
        return res

    def leaf(self, prs, w, live):
        self.stats["leaves"] += 1
        return self.mk(("pave", self.prune(prs, w, live)))

    def _solveB(self, Bn, U, live, d, skip0):
        bd = self.bd
        for j in live:
            p = bd.placements[j]
            if p & Bn == p:
                self.stats["fail_black_won"] = self.stats.get("fail_black_won", 0) + 1
                self.rec("B", d, result="black won")
                return None
        free = U & ~Bn
        q = self.oracle.query
        if not skip0:
            r = q(free, live, allow_w=False, budget=self.budget)
            if r[0] == "sat":
                self.rec("B", d, result="paved")
                return self.leaf(r[2], None, live)
        if d == 0:
            self.rec("B", d, result="no depth left")
            return None
        stab = self.stabilizer(Bn, U)
        reps = set()
        for c in bd.cells(free):
            reps.add(min(bd.perms[g][c] for g in stab))
        order = sorted(reps, key=lambda c: -self.score(Bn, live, c))
        children = {}
        hard = []
        cores = {}
        # Group test (monotonicity): if no single White reply + paving exists at P itself,
        # none exists after any extra Black stone either, so every Black move is hard.
        G = q(free, live, allow_w=True, budget=self.budget)
        if G[0] != "sat":
            hard = order
            cores = {b: G[1] for b in order}
        else:
            pending = order

            def pile(w, prs, pending):
                prs = self.prune(prs, w, live)
                used = 0
                for a, c in prs:
                    used |= (1 << a) | (1 << c)
                if w is not None:
                    used |= 1 << w
                # lazy: interned only if this node succeeds (failed subtrees used to keep
                # millions of pavings alive in the node store, ~3 GB/h on 9x9)
                self.stats["leaves"] += 1
                leaf = ("pave", prs)
                rest = []
                for c in pending:
                    if used >> c & 1:
                        rest.append(c)
                    else:
                        children[c] = (w, leaf)
                return rest

            pending = pile(G[1], G[2], pending)
            # Phase 1: Black moves on cells the group paving used; one query each, piled.
            while pending:
                b = pending[0]
                r = q(free & ~(1 << b), live, allow_w=True, budget=self.budget)
                if r[0] != "sat":
                    hard.append(b)
                    cores[b] = r[1]
                    pending.pop(0)
                    continue
                pending = pile(r[1], r[2], pending)
                assert b not in pending
        rec = self.rec("B", d, moves={})
        if rec is not None:
            for c in order:
                rec["moves"][bd.name(c)] = (["pave", bd.name(children[c][0]) if children[c][0] is not None
                                             else None] if c in children else ["pending", None])
        if hard and d == 1:
            self.stats["fail_depth"] = self.stats.get("fail_depth", 0) + 1
            if rec is not None:
                for c in hard:
                    rec["moves"][bd.name(c)][0] = "no depth left"
            return None
        # Phase 2: deeper White replies for the hard Black moves (most dangerous first).
        for b in hard:
            if rec is not None:
                rec["moves"][bd.name(b)][0] = "searching"
            self.path.append(b)
            got = self.solveW(Bn | (1 << b), U, live, d, cores[b], b)
            self.path.pop()
            if rec is not None:
                rec["moves"][bd.name(b)] = (["open", None] if got is None
                                            else ["proved", bd.name(got[0]) if got[0] is not None else None])
            if got is None:
                if rec is not None:
                    for m in rec["moves"].values():
                        if m[0] == "pending":
                            m[0] = "skipped"
                return None
            children[b] = got
        return self.mk(("moves", tuple(sorted(
            (b, w, self.mk(c) if isinstance(c, tuple) else c) for b, (w, c) in children.items()))))

    def solveW(self, B, U, live, d, core, b):
        """White to move after Black's stone b (B includes b); U/live from before the move.
        Known: no single White reply leads to a paving (Phase 1 failed), so children skip
        Phase 0."""
        if self.policy and d >= self.POLICY_D:
            return self.policy_reply(B, U, live, d, core, b)
        bd = self.bd
        W = bd.full & ~U
        T = 0
        for j in live:
            rem = bd.placements[j] & ~B
            if rem and rem & (rem - 1) == 0:
                T |= rem
        if popcount(T) >= 2:
            self.stats["fail_double_threat"] = self.stats.get("fail_double_threat", 0) + 1
            self.rec("W", d, result="double threat")
            return None
        if T:
            self.stats["forced"] = self.stats.get("forced", 0) + 1
            cands = [T.bit_length() - 1]
        else:
            free = U & ~B
            cnt = {}
            for j in core:
                for c in bd.cells(bd.placements[j] & free):
                    cnt[c] = cnt.get(c, 0) + 1
            for j in bd.cell_pl[b]:
                p = bd.placements[j]
                if not p & W:
                    for c in bd.cells(p & free):
                        cnt[c] = cnt.get(c, 0) + 1
            k = self.wide if self.root_d - d < self.wide_levels else self.beam
            Z = self.threat_zone(B, W) if self.zone else None
            if Z is not None:
                # Black wins if White passes; a reply outside that proof's support loses to it
                # (zone rule R5), so only zone cells can work.
                Z &= free
                if not Z:
                    self.stats["fail_zone_empty"] = self.stats.get("fail_zone_empty", 0) + 1
                    self.rec("W", d, result="empty threat zone")
                    return None
                k = max(k, self.zone_beam)
                cands = self.distinct(B, U, sorted(bd.cells(Z), key=lambda c: (-cnt.get(c, 0),
                                                                              -self.score(B, live, c))))[:k]
            else:
                if self.wmodel is not None:
                    import wfeat
                    cands = self.distinct(B, U, wfeat.rank(bd, B, W, b, list(bd.cells(free)), live, cnt, self.wmodel))
                else:
                    cands = self.distinct(B, U, sorted(cnt, key=lambda c: (-cnt[c], -self.score(B, live, c))))
                if self.audit and 2 <= d <= self.audit:
                    # every free cell, core/threat-scored ones first (cells outside cnt last)
                    rest = sorted((c for c in bd.cells(free) if c not in cnt), key=lambda c: -self.score(B, live, c))
                    full = self.distinct(B, U, cands + [c for c in rest if c not in cands])
                if self.lost is not None:
                    pool = cands[: self.lost_pool]
                    cands = [c for c in pool if not self.lost(B, W | (1 << c))]
                    self.stats["card_lost"] = self.stats.get("card_lost", 0) + len(pool) - len(cands)
                    if not cands:
                        self.stats["fail_cards"] = self.stats.get("fail_cards", 0) + 1
                        self.rec("W", d, result="every candidate card-lost")
                        return None
                if self.value is not None:
                    cands = self.vrank(B, W, cands[: self.value_pool])
                if self.mix:
                    lset = set(live)
                    thr = self.distinct(B, U, sorted(bd.cells(free), key=lambda c: -self.tscore(B, lset, c)))
                    head = cands[: max(0, k - self.mix)]
                    for c in thr:
                        if len(head) >= k:
                            break
                        if c not in head and (self.lost is None or not self.lost(B, W | (1 << c))):
                            head.append(c)
                    cands = head + [c for c in cands if c not in head]
                cands = cands[:k]
        if T or Z is not None or not self.audit or not 2 <= d <= self.audit:
            full = None
        rec = self.rec("W", d, forced=bool(T), cands={bd.name(w): "pending" for w in cands})
        for rank, w in enumerate(cands):
            if rec is not None:
                rec["cands"][bd.name(w)] = "searching"
            self.path.append(w)
            cid = self.solveB(B, W | (1 << w), d - 1, skip0=True)
            self.path.pop()
            if rec is not None:
                rec["cands"][bd.name(w)] = "open" if cid is None else "proved"
            if cid is not None:
                if rec is not None:
                    for c in rec["cands"]:
                        if rec["cands"][c] == "pending":
                            rec["cands"][c] = "skipped"
                h = self.stats.setdefault("win_rank", {})
                h[rank] = h.get(rank, 0) + 1
                return (w, cid)
        if full is not None:
            a = self.stats.setdefault("audit", {})
            tried = set(cands)
            for rank, w in enumerate(full):
                if w in tried or (self.lost is not None and self.lost(B, W | (1 << w))):
                    continue
                self.path.append(w)
                cid = self.solveB(B, W | (1 << w), d - 1, skip0=True)
                self.path.pop()
                if cid is not None:
                    key = f"d{d}:r{rank}"
                    a[key] = a.get(key, 0) + 1
                    if self.audit_dump is not None:
                        self.audit_dump.write(json.dumps({"rows": bd.R, "cols": bd.C, "B": B, "W": W, "b": b,
                                                          "w": w, "rank": rank, "d": d, "order": full}) + "\n")
                        self.audit_dump.flush()
                    return (w, cid)
            a[f"d{d}:none"] = a.get(f"d{d}:none", 0) + 1
        return None

    # ---- top level ------------------------------------------------------------------------
    def prove(self, B0: int, W0: int, max_depth: int, min_depth: int = 0):
        if self.policy:
            t0 = time.time()
            r = self.solveB(B0, W0, self.POLICY_D + 100)
            if self.log:
                self.log(f"policy look {self.policy}: {'PROVED' if r is not None else 'no proof'} "
                         f"({time.time() - t0:.1f}s, {self.stats['bnodes']} B-nodes, {self.oracle.calls} SAT calls, "
                         f"stats {self.stats})")
            return (r, self.policy) if r is not None else (None, None)
        for d in range(min_depth, max_depth + 1):
            t0 = time.time()
            self.begin_iter(d)
            r = self.solveB(B0, W0, d)
            if self.log:
                self.log(f"depth {d}: {'PROVED' if r is not None else 'no proof'} "
                         f"({time.time() - t0:.1f}s, {self.stats['bnodes']} B-nodes, "
                         f"{self.oracle.calls} SAT calls [{self.oracle.summary()}], {len(self.tt_fail)} TT fails)")
                if self.audit:
                    self.log(f"  audit {self.stats.get('audit', {})} win_rank {self.stats.get('win_rank', {})}")
            self.write_report()
            if r is not None:
                if self.log:
                    self.log(f"winning-candidate rank histogram: {self.stats.get('win_rank')}")
                return r, d
        return None, None

    def export(self, root: int, B0: int, W0: int):
        """Node table restricted to nodes reachable from root, renumbered."""
        order = {}
        out = []

        def visit(i, g=0):
            t = self.nodes[i]
            if t[0] == "xf":
                return visit(t[2], self.compose(g, t[1]))
            if (i, g) in order:
                return order[(i, g)]
            perm = self.bd.perms[g]
            if t[0] == "pave":
                node = {"pave": [sorted((perm[a], perm[b])) for a, b in t[1]]}
            else:
                node = {"moves": [[perm[b], None if w is None else perm[w], visit(c, g)]
                                  for b, w, c in t[1]]}
            order[(i, g)] = len(out)
            out.append(node)
            return order[(i, g)]

        import sys
        sys.setrecursionlimit(100000)
        r = visit(root)
        bd = self.bd
        return {
            "format": "snaky-cert-v1", "claim": "white",
            "rows": bd.R, "cols": bd.C, "shape": [list(p) for p in bd.shape],
            "black": bd.cells(B0), "white": bd.cells(W0),
            "root": r, "nodes": out,
        }
