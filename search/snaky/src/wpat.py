#!/usr/bin/env -S uv run --quiet --with numpy python3
"""White patterns: which White replies resist, and do simple White strategies find them?

Corpus: `snaky label` JSON lines.  A group is (point, d): Black to move at `point`, Black
plays the split move `d`, and every White reply `w` in the split's zone is labelled proved
(Black still wins within the timeout) or not.  An unproved reply is a *resister*.  A reply
outside the zone is beaten by the split's pass proof.

    wpat.py mine LABELS            resist rate by feature (offset from d, contact, potential rank)
    wpat.py eval LABELS [--strategy NAME ...]
                                   per strategy: how often its reply is a resister

A strategy maps (B, W after Black's d, d) to one White cell.  Scoring a group: `hit` when
the pick is a resister, `proved` when it is a labelled proved reply, `outside` when it is
not in the zone (also refuted).  Groups with no resister are counted apart: no White reply
there survives the timeout, so a strategy must keep Black from reaching them.
"""
import argparse
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from game import Board, shape_cells  # noqa: E402
from heur import Game  # noqa: E402

N = 15
NB4 = ((1, 0), (-1, 0), (0, 1), (0, -1))
NB8 = NB4 + ((1, 1), (1, -1), (-1, 1), (-1, -1))


def groups(path):
    g = collections.OrderedDict()
    for line in open(path):
        r = json.loads(line)
        key = (r["point"], r["d"])
        if key not in g:
            B = set(r["B"])
            W = set(r["W"])
            g[key] = {"B": B, "W": W - set(), "d": None, "replies": {}}
        g[key]["replies"][r["w"]] = r["proved"]
        g[key]["Wall"] = g[key].get("Wall", set()) | {_cell(r["w"])}
    out = []
    for (point, d), x in g.items():
        dc = _cell(d)
        B = x["B"]
        # label positions are after White's reply: drop each group's own replies from W
        W = x["W"] - x["Wall"]
        out.append({"point": point, "d": dc, "B": B, "W": W,
                    "replies": {_cell(w): p for w, p in x["replies"].items()}})
    return out


def _cell(name):
    return (int(name[1:]) - 1) * N + "abcdefghijklmno".index(name[0])


def _name(c):
    return f"{'abcdefghijklmno'[c % N]}{c // N + 1}"


class Pos:
    """Game state after Black's split move d (White to move)."""

    def __init__(self, bd, grp):
        self.g = Game(bd)
        for c in sorted(grp["B"]):
            self.g.play(c, 1)
        for c in sorted(grp["W"]):
            self.g.play(c, 2)
        self.d = grp["d"]
        self.B, self.W = grp["B"], grp["W"]

    def free(self):
        return [c for c in range(N * N) if self.g.color[c] == 0]


def fold(dx, dy):
    a, b = abs(dx), abs(dy)
    return (a, b) if a >= b else (b, a)


def contacts(pos, c, nb):
    x, y = c % N, c // N
    n = 0
    for dx, dy in nb:
        u, v = x + dx, y + dy
        if 0 <= u < N and 0 <= v < N and pos.g.color[v * N + u] == 1:
            n += 1
    return n


def through_d(pos, base):
    """Potential over live placements containing d only."""
    g, sc = pos.g, collections.Counter()
    for j in g.cell_pl[pos.d]:
        if g.wcnt[j]:
            continue
        v = base ** g.bcnt[j]
        for c in g.pcells[j]:
            if g.color[c] == 0:
                sc[c] += v
    return sc


def _argmax(sc):
    return max(sorted(sc), key=lambda c: sc[c]) if sc else None


def strategies():
    s = {}
    for b in (2, 4, 8, 16, 64):
        s[f"pot{b}"] = (lambda b: lambda p: _argmax(p.g.eval_cells(b)))(b)
        s[f"thr_d{b}"] = (lambda b: lambda p: _argmax(through_d(p, b)))(b)
    # contact first: among cells touching d, the highest potential
    for b in (4, 16):
        def touch(p, b=b):
            sc = p.g.eval_cells(b)
            x, y = p.d % N, p.d // N
            near = {c: v for c, v in sc.items()
                    if max(abs(c % N - x), abs(c // N - y)) == 1}
            return _argmax(near or sc)
        s[f"touch{b}"] = touch
    return {k: _blocking(f) for k, f in s.items()}


def _blocking(f):
    """Every strategy first blocks a Black threat (a live placement one stone short)."""
    def g(p):
        thr = p.g.threats()
        return min(thr) if thr else f(p)
    return g


def mine(a):
    bd = Board(N, N, shape_cells("snaky"))
    G = [x for x in groups(a.labels) if any(not v for v in x["replies"].values())]
    tot = collections.Counter()
    res = collections.Counter()
    feats = {"offset": (tot, res)}
    adj4t, adj4r = collections.Counter(), collections.Counter()
    adj8t, adj8r = collections.Counter(), collections.Counter()
    rkt = {b: collections.Counter() for b in (4, 16)}
    rkr = {b: collections.Counter() for b in (4, 16)}
    for x in G:
        pos = Pos(bd, x)
        dx0, dy0 = x["d"] % N, x["d"] // N
        pots = {b: pos.g.eval_cells(b) for b in rkt}
        ranks = {b: {c: i for i, c in enumerate(sorted(x["replies"], key=lambda c: -pots[b].get(c, 0)))}
                 for b in rkt}
        for w, proved in x["replies"].items():
            r = 0 if proved else 1
            o = fold(w % N - dx0, w // N - dy0)
            tot[o] += 1
            res[o] += r
            a4, a8 = contacts(pos, w, NB4), contacts(pos, w, NB8)
            adj4t[a4] += 1
            adj4r[a4] += r
            adj8t[a8] += 1
            adj8r[a8] += r
            for b in rkt:
                k = min(ranks[b][w], 5)
                rkt[b][k] += 1
                rkr[b][k] += r
    base = sum(res.values()) / sum(tot.values())
    print(f"{len(G)} groups with a resister; base resist rate {base:.3f}")

    def table(title, t, r, keyfmt=str, min_n=50, top=None):
        print(f"\n{title}  (n, resist rate, lift)")
        keys = sorted(t, key=lambda k: -r[k] / t[k] if t[k] else 0)
        keys = [k for k in keys if t[k] >= min_n]
        for k in keys[:top] if top else sorted(keys):
            print(f"  {keyfmt(k):12} {t[k]:6} {r[k] / t[k]:.3f} {r[k] / t[k] / base:5.2f}")
    table("offset from d (folded |dx|>=|dy|)", tot, res, top=20)
    table("4-contacts with Black", adj4t, adj4r)
    table("8-contacts with Black", adj8t, adj8r)
    for b in rkt:
        table(f"rank by potential base {b} (5 = 5+)", rkt[b], rkr[b])


class Oracle:
    """What the corpus knows about Q = (B, W + w), Black to move: 'proved' (a certificate is in
    the cache, any symmetry), 'outside' (w is outside the pass-proof zone of (B, W), so Black's
    pass proof beats it), 'resists' (labelled unproved, or a recorded solver failure), else
    'unknown'."""

    def __init__(self, bd, cache, labels):
        self.bd, self.cache = bd, cache
        self.proved = {f[:-5] for f in os.listdir(cache) if f.endswith(".json") and f.count("-") == 1}
        self.failed = set()
        fp = os.path.join(cache, "fails.jsonl")
        if os.path.exists(fp):
            self.failed = {json.loads(line)["key"] for line in open(fp)}
        self.labels = {}
        for line in open(labels):
            r = json.loads(line)
            self.labels[r["key"]] = r["proved"]
        self.zones = {}

    def key(self, B, W):
        return "B" + "_".join(sorted(map(_name, B))) + "-W" + "_".join(sorted(map(_name, W)))

    def keys(self, B, W):
        bm = sum(1 << c for c in B)
        wm = sum(1 << c for c in W)
        for g in range(len(self.bd.perms)):
            yield self.key(self.bd.cells(self.bd.apply(g, bm)), self.bd.cells(self.bd.apply(g, wm)))

    def zone(self, B, W):
        k = self.key(B, W)
        if k not in self.zones:
            f = os.path.join(self.cache, "scout", k + "-L2.json")
            self.zones[k] = _supp(json.load(open(f))) if os.path.exists(f) else None
        return self.zones[k]

    def status(self, B, W, w):
        Z = self.zone(B, W)
        if Z is not None and w not in Z:
            return "outside"
        ks = list(self.keys(B, set(W) | {w}))
        if any(k in self.proved for k in ks):
            return "proved"
        lab = [self.labels[k] for k in ks if k in self.labels]
        if any(lab):
            return "proved"
        if lab or any(k in self.failed for k in ks):
            return "resists"
        return "unknown"


def _supp(c):
    nodes, S, seen, stack = c["nodes"], set(), set(), [c["root"]]
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        n = nodes[i]
        if "play" in n:
            S.add(n["play"])
            stack.append(n["next"])
        elif "won" in n:
            S.update(n["won"])
        else:
            S.update(n["zone"])
            stack.extend(ch for _, ch in n["replies"])
    return S


def evaluate(a):
    bd = Board(N, N, shape_cells("snaky"))
    orc = Oracle(bd, a.cache, a.labels)
    G = [x for x in groups(a.labels) if orc.zone(x["B"], x["W"]) is not None]
    if a.limit:
        G = G[:a.limit]
    S = strategies()
    for nm in a.strategy or []:
        if nm.endswith(".json"):
            S[nm] = learned(nm)
    names = a.strategy or list(S)
    print(f"{len(G)} groups with a scout zone")
    pos = [Pos(bd, x) for x in G]
    for nm in names:
        c = collections.Counter(orc.status(x["B"], x["W"], S[nm](p)) for x, p in zip(G, pos))
        n = len(G)
        known = n - c["unknown"]
        print(f"  {nm:10} resists {c['resists']:5}  proved {c['proved']:5}  outside {c['outside']:5}"
              f"  unknown {c['unknown']:5}   resist/known {c['resists'] / max(known, 1):.3f}")


FEATS = ["lp2", "lp4", "lp16", "lpd4", "c4", "c8", "o10", "o11", "o20", "o21", "dist", "wnear",
         "rk4_0", "rk4_1", "rk4_2"]


def features(g, d, cells):
    """Feature rows for White candidate cells after Black's move d."""
    import math
    p4 = g.eval_cells(4)
    p2, p16 = g.eval_cells(2), g.eval_cells(16)
    pd = through_d(_P(g, d), 4)
    order = sorted(p4, key=lambda c: (-p4[c], c))
    rk = {c: i for i, c in enumerate(order[:3])}
    p = _P(g, d)
    dx0, dy0 = d % N, d // N
    rows = []
    for c in cells:
        o = fold(c % N - dx0, c // N - dy0)
        wn = sum(1 for u in range(-1, 2) for v in range(-1, 2)
                 if 0 <= c % N + u < N and 0 <= c // N + v < N and g.color[(c // N + v) * N + c % N + u] == 2)
        rows.append([math.log1p(p2.get(c, 0)), math.log1p(p4.get(c, 0)), math.log1p(p16.get(c, 0)),
                     math.log1p(pd.get(c, 0)), contacts(p, c, NB4), contacts(p, c, NB8),
                     o == (1, 0), o == (1, 1), o == (2, 0), o == (2, 1), max(o), wn,
                     rk.get(c) == 0, rk.get(c) == 1, rk.get(c) == 2])
    return rows


def _cands(g, d):
    sc = g.eval_cells(4)
    return sorted(sc, key=lambda c: (-sc[c], c))[:24]


def fit(a):
    """Conditional-logit White policy: softmax over each group's labelled replies, maximizing
    the probability mass on resisters.  Saves weights as JSON."""
    import numpy as np
    bd = Board(N, N, shape_cells("snaky"))
    X, Y, gid = [], [], []
    G = [x for x in groups(a.labels) if 0 < sum(not v for v in x["replies"].values()) < len(x["replies"])]
    for i, x in enumerate(G):
        p = Pos(bd, x)
        ws = sorted(x["replies"])
        X += features(p.g, x["d"], ws)
        Y += [0.0 if x["replies"][w] else 1.0 for w in ws]
        gid += [i] * len(ws)
    X, Y, gid = np.array(X, float), np.array(Y), np.array(gid)
    mu, sd = X.mean(0), X.std(0) + 1e-9
    Z = (X - mu) / sd
    test = (gid % a.folds) == 0
    w = np.zeros(Z.shape[1])
    for it in range(a.iters):
        s = Z @ w
        e = np.exp(s - s.max())
        den = np.bincount(gid, e)
        num = np.bincount(gid, e * Y)
        pr = e / den[gid]
        pres = e * Y / np.maximum(num[gid], 1e-300)
        tr = ~test
        grad = ((pres - pr)[tr, None] * Z[tr]).sum(0) / tr.sum() - 1e-3 * w
        w += a.lr * grad
    s = Z @ w
    top = {}
    for i, sc, y in zip(gid, s, Y):
        if i not in top or sc > top[i][0]:
            top[i] = (sc, y)
    for nm, sel in (("train", lambda i: i % a.folds != 0), ("test", lambda i: i % a.folds == 0)):
        v = [y for i, (sc, y) in top.items() if sel(i)]
        print(f"{nm}: top pick resists {np.mean(v):.3f} over {len(v)} groups")
    for f, x in sorted(zip(FEATS, w), key=lambda t: -abs(t[1])):
        print(f"  {f:6} {x:+.3f}")
    json.dump({"feats": FEATS, "w": w.tolist(), "mu": mu.tolist(), "sd": sd.tolist()}, open(a.out, "w"))


def learned(path):
    m = json.load(open(path))
    import numpy as np
    w, mu, sd = (np.array(m[k]) for k in ("w", "mu", "sd"))

    def f(p):
        cs = _cands(p.g, p.d)
        if not cs:
            return None
        s = ((np.array(features(p.g, p.d, cs), float) - mu) / sd) @ w
        return cs[int(np.argmax(s))]
    return _blocking(f)


def _avoiding(S, bd, orc, k):
    """1-ply lookahead against the proof cache: take the strategy's pick unless the position it
    leads to is already proved; then try the next of the top-k potential cells."""
    def f(p):
        first = S(p)
        if p.g.threats():
            return first
        B = bd.cells(p.g.B)
        W = bd.cells(p.g.W)
        for c in [first] + [c for c in _cands(p.g, p.d)[:k] if c != first]:
            if not any(x in orc.proved for x in orc.keys(B, W + [c])):
                return c
        return first
    return f


class _P:
    def __init__(self, g, d):
        self.g, self.d = g, d


def duel(a):
    """Black searches for a forced win against one fixed White strategy (iterative deepening on
    Black moves).  A Black-to-move position with a certificate in the cache counts as won."""
    import time
    bd = Board(N, N, shape_cells("snaky"))
    orc = Oracle(bd, a.cache, a.labels)
    S = learned(a.strategy) if a.strategy.endswith(".json") else strategies()[a.strategy]
    if a.avoid:
        S = _avoiding(S, bd, orc, a.avoid)
    g = Game(bd)
    for c in a.black.split(","):
        g.play(_cell(c), 1)
    for c in filter(None, a.white.split(",")):
        g.play(_cell(c), 2)
    blk = [_cell(c) for c in a.black.split(",")]
    if len(blk) > len(bd.cells(g.W)):  # White to move first
        w = S(_P(g, blk[-1]))
        print(f"White opens {_name(w)}")
        g.play(w, 2)
    lost = set()                       # (B, W, depth): no win within depth
    stats = collections.Counter()

    def cands():
        thr = g.threats()
        if thr:
            return sorted(thr)
        sc = g.eval_cells(a.base)
        return sorted(sc, key=lambda c: (-sc[c], c))[:a.width]

    def dfs(depth):
        stats["nodes"] += 1
        B, W = bd.cells(g.B), bd.cells(g.W)
        if any(k in orc.proved for k in orc.keys(B, W)):
            stats["cache"] += 1
            return ["cache"]
        if depth == 0 or (g.B, g.W, depth) in lost:
            return None
        for b in cands():
            g.play(b, 1)
            try:
                if g.black_won():
                    return [_name(b), "won"]
                if len(g.threats()) >= 2:
                    return [_name(b), "double"]
                w = S(_P(g, b))
                g.play(w, 2)
                try:
                    r = dfs(depth - 1)
                finally:
                    g.undo()
                if r:
                    return [_name(b), _name(w)] + r
            finally:
                g.undo()
        lost.add((g.B, g.W, depth))
        return None

    t0 = time.time()
    for depth in range(1, a.depth + 1):
        r = dfs(depth)
        print(f"depth {depth}: {'WIN ' + ' '.join(r) if r else 'none'}  "
              f"nodes {stats['nodes']} cache-hits {stats['cache']} {time.time() - t0:.0f}s", flush=True)
        if r:
            return


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("mine")
    m.add_argument("labels")
    e = sub.add_parser("eval")
    e.add_argument("labels")
    e.add_argument("--strategy", action="append")
    e.add_argument("--limit", type=int)
    e.add_argument("--cache", required=True)
    f = sub.add_parser("fit")
    f.add_argument("labels")
    f.add_argument("--out", required=True)
    f.add_argument("--folds", type=int, default=5)
    f.add_argument("--iters", type=int, default=3000)
    f.add_argument("--lr", type=float, default=0.5)
    d = sub.add_parser("duel")
    d.add_argument("strategy")
    d.add_argument("--black", default="h8")
    d.add_argument("--white", default="")
    d.add_argument("--depth", type=int, default=6)
    d.add_argument("--width", type=int, default=12)
    d.add_argument("--base", type=float, default=4.0)
    d.add_argument("--avoid", type=int, default=0, help="1-ply cache lookahead over the top K cells")
    d.add_argument("--labels", required=True)
    d.add_argument("--cache", required=True)
    a = ap.parse_args()
    {"mine": mine, "eval": evaluate, "duel": duel, "fit": fit}[a.cmd](a)


if __name__ == "__main__":
    main()
