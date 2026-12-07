"""The checker must FAIL on corrupted certificates (a check that cannot fail is not a check).
Each test first shows the pristine certificate passes (green), then mutates one thing whose
invalidity follows from the rules by construction (red)."""
import json

import pytest


def make(cli, tmp_path, *args):
    cert = tmp_path / "c.json"
    rc, out = cli(*args, "--out", cert)
    assert rc == 0, out
    rc, out = cli("check", cert)
    assert rc == 0 and out.startswith("VALID"), out
    return json.loads(cert.read_text())


def verdict(cli, tmp_path, cert):
    p = tmp_path / "mut.json"
    p.write_text(json.dumps(cert))
    return cli("check", p)


@pytest.fixture
def wcert(cli, tmp_path):
    return make(cli, tmp_path, "white", 7, 7)


@pytest.fixture
def bcert(cli, tmp_path):
    return make(cli, tmp_path, "black", 4, 4, "--shape", "L4", "--moves", 4)


def test_drop_pair(cli, tmp_path, wcert):
    # Pavings are pruned to minimal at creation, so every pair is needed somewhere.
    # A pruned leaf may be reused where a pair is not needed; mutate every leaf's last pair.
    for n in wcert["nodes"]:
        if "pave" in n and n["pave"]:
            n["pave"].pop()
    rc, out = verdict(cli, tmp_path, wcert)
    assert rc == 1 and "contains no pair" in out, out


def test_overlapping_pairs(cli, tmp_path, wcert):
    leaf = next(n for n in wcert["nodes"] if "pave" in n and len(n["pave"]) >= 2)
    leaf["pave"][1][0] = leaf["pave"][0][0]
    rc, out = verdict(cli, tmp_path, wcert)
    assert rc == 1, out


def test_missing_black_move(cli, tmp_path, wcert):
    root = wcert["nodes"][wcert["root"]]
    root["moves"].pop(0)              # children are orbit reps: dropping one loses its orbit
    rc, out = verdict(cli, tmp_path, wcert)
    assert rc == 1 and "no answer to Black move" in out, out


def test_reply_on_occupied_cell(cli, tmp_path, wcert):
    root = wcert["nodes"][wcert["root"]]
    b, w, child = root["moves"][0]
    root["moves"][0] = [b, b, child]
    rc, out = verdict(cli, tmp_path, wcert)
    assert rc == 1 and "not free" in out, out


def test_black_won_not_placement(cli, tmp_path, bcert):
    for n in bcert["nodes"]:
        if "won" in n:
            n["won"] = n["won"][:-1]
    rc, out = verdict(cli, tmp_path, bcert)
    assert rc == 1 and "not a placement" in out, out


def test_zone_too_small(cli, tmp_path, bcert):
    for n in bcert["nodes"]:
        if "zone" in n and n["pass"] is not None and n["zone"]:
            n["zone"] = []
            n["replies"] = []
    rc, out = verdict(cli, tmp_path, bcert)
    assert rc == 1 and "zone misses" in out, out


def test_no_pass_needs_full_zone(cli, tmp_path, bcert):
    for n in bcert["nodes"]:
        if "zone" in n:
            n["pass"] = None
    rc, out = verdict(cli, tmp_path, bcert)
    assert rc == 1 and "no pass child" in out, out


def test_wrong_shape(cli, tmp_path, bcert):
    bcert["shape"] = [[0, 0], [1, 0], [2, 0], [3, 0], [3, 1], [4, 1]]   # Snaky, not Elly
    rc, out = verdict(cli, tmp_path, bcert)
    assert rc == 1, out


def test_cite_teeth(tmp_path):
    """Citations: a valid split cites its parts; a tampered cited file or a citation from the
    wrong position must be rejected."""
    import json
    from conftest import run
    out = tmp_path / "s.json"
    rc, o = run("solve", 15, 15, "--black", "h8,h9", "--leaf", 0.05, "--split-depth", 1,
                "--jobs", 2, "--tt-bits", 20, "--cache", tmp_path / "cache", "--out", out)
    assert rc == 0, o
    rc, o = run("check", out)
    assert rc == 0 and "cited files" in o, o
    top = json.load(open(out))
    inner = tmp_path / "cache" / json.load(open(out))["nodes"][0]["cite"].split("/")[-1]
    split = json.load(open(inner))
    # 1. wrong position: claim the same proof from a different start
    bad = dict(top, black=top["black"][:1])
    p = tmp_path / "bad1.json"
    json.dump(bad, open(p, "w"))
    rc, o = run("check", p)
    assert rc != 0 and o.startswith("INVALID"), o
    # 2. tamper with a cited reply file (its hash no longer matches)
    cited = [n for n in split["nodes"] if "cite" in n]
    victim = tmp_path / "cache" / cited[-1]["cite"]
    data = json.load(open(victim))
    data["nodes"].append({"won": []})
    json.dump(data, open(victim, "w"))
    rc, o = run("check", out)
    assert rc != 0 and "sha256 mismatch" in o, o


def test_white_cite_teeth(cli, tmp_path, wcert):
    """White citations: the 7x7 proof split into one cited file per first move checks VALID; a
    part cited at the wrong position, a dropped first move, or a tampered part must be
    rejected."""
    import subprocess, sys
    from pathlib import Path
    tool = Path(__file__).resolve().parent.parent / "tools" / "white_top.py"
    whole = tmp_path / "whole.json"
    whole.write_text(json.dumps(wcert))
    parts = subprocess.run([sys.executable, tool, "split", whole, tmp_path / "parts"],
                           capture_output=True, text=True, check=True).stdout.split()
    top = tmp_path / "top.json"
    subprocess.run([sys.executable, tool, "build", top, *parts], capture_output=True, check=True)
    rc, out = cli("check", top)
    assert rc == 0 and out.startswith("VALID white") and "cited files" in out, out
    t = json.loads(top.read_text())
    # 1. a cited part claimed at another first move's position
    bad = dict(t, nodes=[dict(n) for n in t["nodes"]])
    root = bad["nodes"][bad["root"]]
    if len(root["moves"]) > 1:
        m0, m1 = root["moves"][0], root["moves"][1]
        root["moves"] = [[m0[0], m0[1], m1[2]], [m1[0], m1[1], m0[2]]] + root["moves"][2:]
        assert verdict(cli, tmp_path, bad)[0] != 0
    # 2. a dropped first move is not covered
    bad = dict(t, nodes=[dict(n) for n in t["nodes"]])
    bad["nodes"][bad["root"]] = {"moves": t["nodes"][t["root"]]["moves"][1:]}
    rc, out = verdict(cli, tmp_path, bad)
    assert rc != 0 and "no answer" in out, out
    # 3. tampering with a cited part breaks its hash
    victim = Path(parts[0])
    data = json.loads(victim.read_text())
    data["nodes"].append({"pave": []})
    victim.write_text(json.dumps(data))
    rc, out = cli("check", top)
    assert rc != 0 and "sha256 mismatch" in out, out
