#!/usr/bin/env python3
"""A top-level White certificate that cites one certificate per Black first move.

  tools/white_top.py build OUT.json CERT...     each CERT starts at (Black {M}, White {R})
  tools/white_top.py split CERT OUTDIR          the inverse, for tests: one file per root move

`build` writes root {"moves": [[M, R, k], ...]} at the empty board, node k = {"cite": CERT
relative to OUT, "sha256": ...}.  The checker covers the other first moves by symmetry (R3)
and checks each cited file from its start position, so no certificate is ever merged into
one JSON (the 15 9 x 9 certificates total about 1 GB).
"""
import gzip, hashlib, json, os, sys


def load(path):
    with (gzip.open if path.endswith(".gz") else open)(path, "rt") as fh:
        return json.load(fh)


def build(out, certs):
    nodes, moves, c0 = [], [], None
    for path in certs:
        c = load(path)
        assert c["claim"] == "white" and len(c["black"]) == 1 and len(c["white"]) == 1, path
        c0 = c0 or c
        assert (c["rows"], c["cols"], c["shape"]) == (c0["rows"], c0["cols"], c0["shape"]), path
        sha = hashlib.sha256(open(path, "rb").read()).hexdigest()
        moves.append([c["black"][0], c["white"][0], len(nodes)])
        nodes.append({"cite": os.path.relpath(os.path.abspath(path), os.path.dirname(os.path.abspath(out))),
                      "sha256": sha})
        print(f"  {os.path.basename(path)}: Black {c['black'][0]}, White {c['white'][0]}, sha256 {sha[:16]}…")
    nodes.append({"moves": moves})
    top = {k: c0[k] for k in ("format", "claim", "rows", "cols", "shape")}
    top.update(black=[], white=[], root=len(nodes) - 1, nodes=nodes)
    with open(out, "w") as fh:
        json.dump(top, fh, separators=(",", ":"))
    print(f"{out}: {len(moves)} first moves cited")


def subcert(c, ch, B, W):
    """The subtree under node ch, renumbered children-first, rooted at (B, W)."""
    nodes, order, out = c["nodes"], {}, []
    stack = [(ch, False)]
    while stack:
        i, done = stack.pop()
        if i in order:
            continue
        nd = nodes[i]
        if done or "moves" not in nd:
            if "moves" in nd:
                nd = {"moves": [[b, w, order[x]] for b, w, x in nd["moves"]]}
            order[i] = len(out)
            out.append(nd)
            continue
        stack.append((i, True))
        stack.extend((x, False) for _, _, x in nd["moves"] if x not in order)
    return {**{k: c[k] for k in ("format", "claim", "rows", "cols", "shape")},
            "black": sorted(B), "white": sorted(W), "root": order[ch], "nodes": out}


def split(cert, outdir):
    c = json.load(open(cert))
    assert c["claim"] == "white" and not c["black"] and not c["white"]
    os.makedirs(outdir, exist_ok=True)
    paths = []
    for b, w, ch in c["nodes"][c["root"]]["moves"]:
        assert w is not None
        p = os.path.join(outdir, f"first-{b}.json")
        json.dump(subcert(c, ch, {b}, {w}), open(p, "w"), separators=(",", ":"))
        paths.append(p)
    print(" ".join(paths))


if __name__ == "__main__":
    if sys.argv[1] == "build":
        build(sys.argv[2], sys.argv[3:])
    elif sys.argv[1] == "split":
        split(sys.argv[2], sys.argv[3])
    else:
        sys.exit(__doc__)
