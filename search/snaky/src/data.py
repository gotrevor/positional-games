"""Training data from certificates: every Black node is a (position, proved-winning move) pair.

A certificate is a DAG of Black and White nodes; walking it from the root with the position
in hand gives, at each Black `play` node, the position (Black stones, White stones, Black to
move) and the move the proof plays there.  `cite` nodes continue into the cited file from the
same position.  Positions are deduplicated per (B, W); the first move seen wins (a position
can have several winning moves, and a certificate records one).
"""
import gzip
import json
import os


def load(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as fh:
        return json.load(fh)


def black_moves(path, out=None, files=None, max_stones=None):
    """{(B, W): move} for every Black play node reachable from `path` (cites followed)."""
    out = {} if out is None else out
    files = set() if files is None else files
    path = os.path.abspath(path)
    if path in files:
        return out
    files.add(path)
    c = load(path)
    nodes, base = c["nodes"], os.path.dirname(path)
    seen = set()
    stack = [(c["root"], frozenset(c["black"]), frozenset(c["white"]))]
    while stack:
        i, B, W = stack.pop()
        if (i, B, W) in seen:
            continue
        seen.add((i, B, W))
        n = nodes[i]
        if max_stones is not None and len(B) + len(W) > max_stones:
            continue
        if "cite" in n:
            black_moves(os.path.join(base, n["cite"]), out, files, max_stones)
        elif "play" in n:
            out.setdefault((B, W), n["play"])
            B2 = B | {n["play"]}
            m = nodes[n["next"]]
            if "won" in m:
                continue
            for w, child in m.get("replies", []):
                stack.append((child, B2, W | {w}))
            if m.get("pass") is not None:
                stack.append((m["pass"], B2, W))
    return out


def collect(paths, max_stones=None):
    out, files = {}, set()
    for p in paths:
        black_moves(p, out, files, max_stones)
    return out, files


def auc(scores, labels):
    """ROC AUC by ranks (ties averaged); labels 1 = proved."""
    pairs = sorted(zip(scores, labels))
    r, ranks, i = 0, [0.0] * len(pairs), 0
    while i < len(pairs):
        j = i
        while j < len(pairs) and pairs[j][0] == pairs[i][0]:
            j += 1
        for k in range(i, j):
            ranks[k] = (i + j + 1) / 2
        i = j
    pos = sum(l for _, l in pairs)
    neg = len(pairs) - pos
    if pos == 0 or neg == 0:
        return float("nan")
    return (sum(rk for rk, (_, l) in zip(ranks, pairs) if l) - pos * (pos + 1) / 2) / (pos * neg)
