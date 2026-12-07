#!/usr/bin/env -S uv run --quiet --with torch python3
"""Learned value for split decisions: P(position is provable within the label budget).

Input: `snaky label` JSON lines (Q = (B, W), Black to move, proved or not within `timeout`).
Model: a small convolutional net on the n x n board (planes: Black, White, on-board), trained
with all 8 board symmetries as augmentation.  Evaluation holds out whole split points (every Q
of a held-out point is unseen), and reports ROC AUC next to a distance baseline: the Chebyshev
distance from White's last stone w to the nearest Black stone (measured 2026-10-06: *far*
replies inside the zone are the hard ones, so the baseline AUC lands below 0.5).

    src/value.py train LABELS --out model.pt [--epochs N] [--holdout 0.2]
    src/value.py splits LOGS... --model model.pt --cache DIR   (replay logged split choices)
"""
import argparse
import json
import random
import sys

import torch
import torch.nn as nn

from data import auc


def planes(B, W, n):
    x = torch.zeros(3, n, n)
    for c in B:
        x[0, c // n, c % n] = 1
    for c in W:
        x[1, c // n, c % n] = 1
    x[2] = 1
    return x


def syms(x):
    out = []
    for k in range(4):
        r = torch.rot90(x, k, (1, 2))
        out += [r, torch.flip(r, (2,))]
    return out


class Net(nn.Module):
    def __init__(self, ch=48, layers=6):
        super().__init__()
        mods = [nn.Conv2d(3, ch, 3, padding=1), nn.ReLU()]
        for _ in range(layers - 1):
            mods += [nn.Conv2d(ch, ch, 3, padding=1), nn.BatchNorm2d(ch), nn.ReLU()]
        self.body = nn.Sequential(*mods)
        self.head = nn.Linear(2 * ch, 1)

    def forward(self, x):
        h = self.body(x)
        return self.head(torch.cat([h.mean((2, 3)), h.amax((2, 3))], 1)).squeeze(1)


def dist_baseline(r, n, idx):
    w = idx[r["w"]]
    return min(max(abs(w // n - b // n), abs(w % n - b % n)) for b in r["B"])


def train(a):
    recs = [json.loads(l) for l in open(a.labels)]
    n = a.n
    names = {f"{chr(ord('a') + c % n)}{c // n + 1}": c for c in range(n * n)}
    pts = sorted({r["point"] for r in recs})
    random.Random(a.seed).shuffle(pts)
    if a.folds:
        hold = {p for i, p in enumerate(pts) if i % a.folds == a.fold}
    else:
        hold = set(pts[:int(len(pts) * a.holdout)])
    tr = [r for r in recs if r["point"] not in hold]
    te = [r for r in recs if r["point"] in hold]
    print(f"{len(recs)} labels ({sum(r['proved'] for r in recs)} proved), {len(pts)} points; "
          f"train {len(tr)}, held out {len(te)} from {len(hold)} points")
    dev = "mps" if torch.backends.mps.is_available() else "cpu"
    X = torch.stack([s for r in tr for s in syms(planes(r["B"], r["W"], n))])
    Y = torch.tensor([float(r["proved"]) for r in tr for _ in range(8)])
    Xt = torch.stack([planes(r["B"], r["W"], n) for r in te])
    Yt = [int(r["proved"]) for r in te]
    net = Net().to(dev)
    opt = torch.optim.AdamW(net.parameters(), lr=2e-3, weight_decay=1e-4)
    lossf = nn.BCEWithLogitsLoss()
    for ep in range(a.epochs):
        net.train()
        perm = torch.randperm(len(X))
        tot = 0.0
        for i in range(0, len(X), 256):
            b = perm[i:i + 256]
            opt.zero_grad()
            loss = lossf(net(X[b].to(dev)), Y[b].to(dev))
            loss.backward()
            opt.step()
            tot += loss.item() * len(b)
        net.eval()
        with torch.no_grad():
            p = torch.sigmoid(net(Xt.to(dev))).cpu().tolist()
        print(f"epoch {ep + 1}: train loss {tot / len(X):.4f}  held-out AUC {auc(p, Yt):.3f}")
    base = auc([-dist_baseline(r, n, names) for r in te], Yt)
    print(f"RESULT net AUC {auc(p, Yt):.3f}  distance-baseline AUC {base:.3f}  "
          f"(held-out {len(te)} labels, {sum(Yt)} proved)")
    if a.out:
        torch.save({"state": net.state_dict(), "holdout": sorted(hold), "n": n}, a.out)
    return 0


def splits(a):
    """Replay logged split choices on the model's held-out points.  For each tried (P, d) with
    a known outcome (PROVED by split / split failed), score d by the predicted chance that every
    zone reply is provable, sum(log p(P + d + w)), and compare with the solver's rule (smaller
    zone first) by AUC against the outcome."""
    import math
    import os
    import re
    from data import load
    nets = []
    for path in a.model:
        m = torch.load(path)
        net = Net()
        net.load_state_dict(m["state"])
        net.eval()
        nets.append((set(m["holdout"]), net))
    n = m["n"]
    hold = set().union(*(h for h, _ in nets))
    names = {f"{chr(ord('a') + c % n)}{c // n + 1}": c for c in range(n * n)}

    def parse(key):
        b, w = key[1:].split("-W")
        return [names[x] for x in b.split("_") if x], [names[x] for x in w.split("_") if x]

    def key(B, W):
        nm = {c: s for s, c in names.items()}
        return "B" + "_".join(sorted(nm[c] for c in B)) + "-W" + "_".join(sorted(nm[c] for c in W))
    outcome = {}
    for f in a.logs:
        for line in open(f):
            line = line.strip()
            mm = re.match(r"(B\S+): PROVED by split on (\S+)", line)
            if mm:
                outcome[(mm.group(1), mm.group(2))] = 1
            mm = re.match(r"(B\S+): split on (\S+) failed", line)
            if mm:
                outcome.setdefault((mm.group(1), mm.group(2)), 0)
    rows = []
    for (P, d), y in sorted(outcome.items()):
        if a.all_points is False and P not in hold:
            continue
        B, W = parse(P)
        B1 = B + [names[d]]
        f = os.path.join(a.cache, "scout", key(B1, W) + "-L2.json")
        if not os.path.exists(f):
            continue
        c = load(f)
        S, seen, stack = set(), set(), [c["root"]]
        nodes = c["nodes"]
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            nd = nodes[i]
            if "play" in nd:
                S.add(nd["play"])
                stack.append(nd["next"])
            elif "won" in nd:
                S.update(nd["won"])
            else:
                S.update(nd.get("zone", []))
                stack += [ch for _, ch in nd.get("replies", [])]
                if nd.get("pass") is not None:
                    stack.append(nd["pass"])
        Z = sorted(S - set(B1) - set(W))
        net = next((nt for h, nt in nets if P in h), nets[0][1])
        with torch.no_grad():
            x = torch.stack([planes(B1, W + [w], n) for w in Z])
            p = torch.sigmoid(net(x)).clamp(1e-6, 1 - 1e-6)
        rows.append((P, d, y, float(p.log().sum()), -len(Z), float(p.min())))
    ys = [r[2] for r in rows]
    print(f"{len(rows)} logged split choices ({sum(ys)} proved) on "
          f"{'all' if a.all_points else 'held-out'} points")
    print(f"RESULT AUC vs outcome: net sum-log-p {auc([r[3] for r in rows], ys):.3f}  "
          f"net min-p {auc([r[5] for r in rows], ys):.3f}  smaller-zone {auc([r[4] for r in rows], ys):.3f}")
    return 0


def score(a):
    """Read JSON lines {"B": [...], "W": [...]} on stdin; print one probability per line."""
    m = torch.load(a.model)
    net = Net()
    net.load_state_dict(m["state"])
    net.eval()
    n = a.n or m["n"]                    # convolutional + global pooling: any square board
    qs = [json.loads(l) for l in sys.stdin if l.strip()]
    if not qs:
        return 0
    with torch.no_grad():
        p = torch.sigmoid(net(torch.stack([planes(q["B"], q["W"], n) for q in qs])))
    for x in p.tolist():
        print(f"{x:.6f}")
    return 0


def serve(a):
    """Persistent scorer: each stdin line is a JSON list of [B, W] pairs (Black to move); each
    stdout line is the JSON list of probabilities.  Keeps the model loaded across requests."""
    m = torch.load(a.model)
    net = Net()
    net.load_state_dict(m["state"])
    net.eval()
    n = a.n or m["n"]
    torch.set_num_threads(1)
    for line in sys.stdin:
        qs = json.loads(line)
        if not qs:
            print("[]", flush=True)
            continue
        with torch.no_grad():
            p = torch.sigmoid(net(torch.stack([planes(B, W, n) for B, W in qs])))
        print(json.dumps([round(x, 6) for x in p.tolist()]), flush=True)
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("train")
    t.add_argument("labels")
    t.add_argument("--out")
    t.add_argument("--n", type=int, default=15)
    t.add_argument("--epochs", type=int, default=12)
    t.add_argument("--holdout", type=float, default=0.2)
    t.add_argument("--seed", type=int, default=1)
    t.add_argument("--folds", type=int, default=0, help="k-fold: hold out points i %% K == FOLD")
    t.add_argument("--fold", type=int, default=0)
    s = sub.add_parser("splits")
    s.add_argument("logs", nargs="+")
    s.add_argument("--model", nargs="+", required=True,
                   help="one or more models; a point is scored by a model that held it out")
    s.add_argument("--cache", required=True)
    s.add_argument("--all-points", action="store_true",
                   help="include points the model trained on (leaky; for scale only)")
    sc = sub.add_parser("score")
    sc.add_argument("--n", type=int, default=0, help="board side (default: the model's)")
    sc.add_argument("--model", required=True)
    sv = sub.add_parser("serve")
    sv.add_argument("--n", type=int, default=0, help="board side (default: the model's)")
    sv.add_argument("--model", required=True)
    a = ap.parse_args()
    return {"train": train, "splits": splits, "score": score, "serve": serve}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
