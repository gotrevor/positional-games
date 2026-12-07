"""Self-play harness, VCF solver and lambda prover (src/heur.py, src/lam.py).

Hand-worked positions on 9x9 (cell names: column letter + row, a1 bottom-left).  Snaky
placements used below, as (x, y) offsets of the 8 orientations:
  A = {a1 b1 c1 d1 d2 e2}     the base shape {(0,0)..(3,0),(3,1),(4,1)}
  P = {a5 b5 c5 d5 d6 e6}     the base shape moved up 4 rows
  V = {d2 d3 d4 d5 e2 e1}     column of four d2-d5 plus the domino e2, e1 (a vertical turn)
  Q = {a5 b5 c5 d5 d4 e4}     the base shape mirrored top-to-bottom
"""
import glob
import json
import os

from conftest import run

CHECK_VALID = "VALID black"


def check(path):
    rc, out = run("check", path)
    return rc, out


def test_vcf_immediate_win(tmp_path):
    # Black owns A minus e2.  Any placement holding a1..d1 is horizontal with row-1 four a1-d1;
    # its domino is d2,e2 (the other side is off-board), so A is the only five: threat e2.
    cert = tmp_path / "c.json"
    rc, out = run("vcf", 9, 9, "--black", "a1,b1,c1,d1,d2", "--out", cert)
    assert rc == 0 and "len=1 line=e2#" in out, out
    rc, out = check(cert)
    assert rc == 0 and out.startswith(CHECK_VALID), out


def test_vcf_double_five(tmp_path):
    # Black owns P, V, Q minus their shared cell d5 (and minus e6, e1, e4).  Black d5 completes
    # three fives with three different threat cells e6, e1, e4: a double five.
    cert = tmp_path / "c.json"
    rc, out = run("vcf", 9, 9, "--black", "a5,b5,c5,d6,d2,d3,d4,e2", "--out", cert)
    assert rc == 0 and "len=1 line=d5!" in out, out
    rc, out = check(cert)
    assert rc == 0 and out.startswith(CHECK_VALID), out


def test_no_vcf_with_three_stones():
    # A five needs 5 Black stones in one placement after Black's move, so 4 before it.
    rc, out = run("vcf", 9, 9, "--black", "a1,c3,e5")
    assert rc == 1 and out.startswith("NO VCF"), out


def test_selfplay_certs_all_valid(tmp_path):
    d = tmp_path / "certs"
    rc, out = run("selfplay", 12, 12, "--white", "vcf", "--games", 4, "--jobs", 2,
                  "--cert-dir", d, "--out", tmp_path / "g.jsonl")
    assert rc == 0 and out.startswith("SELFPLAY"), out
    files = glob.glob(str(d / "*.json"))
    assert files, "no certificate emitted, so this test checks nothing"
    for f in files:
        rc, o = check(f)
        assert rc == 0 and o.startswith(CHECK_VALID), (f, o)
    for line in open(tmp_path / "g.jsonl"):
        r = json.loads(line)
        if r["winner"] == "black":
            assert len(r["won"]) == 6


def test_selfplay_deterministic(tmp_path):
    outs = []
    for i in range(2):
        f = tmp_path / f"g{i}.jsonl"
        run("selfplay", 9, 9, "--white", "hsp", "--games", 1, "--seed", 7, "--jobs", 1,
            "--out", f)
        outs.append(json.loads(open(f).read())["moves"])
    assert outs[0] == outs[1]


def test_frontier_certs_valid_and_teeth(tmp_path):
    g = tmp_path / "g.jsonl"
    run("selfplay", 15, 15, "--white", "vcf", "--games", 1, "--jobs", 1, "--out", g)
    d = tmp_path / "lam"
    rc, out = run("frontier", g, "--level", 1, "--d", 2, "--per", 60, "--slack", 0,
                  "--cert-dir", d)
    assert rc == 0 and out.startswith("FRONTIER"), out
    files = sorted(glob.glob(str(d / "*.json")), key=os.path.getsize)
    assert files
    for f in files:
        rc, o = check(f)
        assert rc == 0 and o.startswith(CHECK_VALID), (f, o)
    # Teeth: drop one reply from a zone node with >= 2 replies in the biggest certificate.
    cert = json.load(open(files[-1]))
    zs = [n for n in cert["nodes"] if "zone" in n and len(n["replies"]) >= 2]
    assert zs, "biggest certificate has no multi-reply zone node"
    zs[0]["replies"].pop()
    bad = tmp_path / "bad.json"
    json.dump(cert, open(bad, "w"))
    rc, o = check(bad)
    assert rc != 0 and not o.startswith(CHECK_VALID), o


def test_lambda_timeouts_restore_position(tmp_path):
    # Regression (2026-10-05): a lambda Timeout raised mid-search skipped the undo() calls, so
    # the game went on from a corrupted board and crashed playing on an occupied cell.  Tiny
    # per-call clocks force many timeouts; the games must finish and stay legal.
    f = tmp_path / "g.jsonl"
    rc, out = run("selfplay", 12, 12, "--white", "lam", "--black", "lam", "--lam-level", 2,
                  "--lam-depth", 3, "--lam-time", 0.05, "--games", 2, "--jobs", 2, "--out", f)
    assert rc == 0 and out.startswith("SELFPLAY"), out
    for line in open(f):
        cells = [c for c, _ in json.loads(line)["moves"]]
        assert len(cells) == len(set(cells))


def test_incremental_threat_sets_match_rescan():
    # Game keeps `fives` / `fours` (live placements with 5 / 4 Black stones) incrementally;
    # after every random play or undo they must equal a from-scratch rescan.
    import random
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(__file__)), "src"))
    from game import Board, shape_cells
    from heur import Game
    bd = Board(12, 12, shape_cells("snaky"))
    g = Game(bd)
    rng = random.Random(1)
    for step in range(4000):
        free = [c for c in range(bd.N) if g.color[c] == 0]
        if g.hist and (rng.random() < 0.4 or not free):
            g.undo()
        else:
            g.play(rng.choice(free), rng.choice([1, 1, 2]))
        live = [j for j in range(g.P) if g.wcnt[j] == 0]
        assert g.fives == {j for j in live if g.bcnt[j] == 5}, step
        assert g.fours == {j for j in live if g.bcnt[j] == 4}, step


def test_lam_handicap3_checks(tmp_path):
    # Found 2026-10-05 inside a self-play refutation (seed 407): with Black c10 f10 f11 and no
    # White stones, Black to move wins on 15x15.  The certificate must pass the checker.
    cert = tmp_path / "c.json"
    rc, out = run("lam", 15, 15, "--black", "c10,f10,f11", "--level", 2, "--depth", 3,
                  "--timeout", 120, "--out", cert)
    assert rc == 0 and out.startswith("BLACK WINS"), out
    rc, o = check(cert)
    assert rc == 0 and o.startswith(CHECK_VALID), o


def test_lam_finds_nothing_on_8x8():
    # Snaky loses on 8x8 (Halupczok & Schlage-Puchta 2007, Thm 1(3)), so any Black proof from
    # the empty 8x8 board would be a soundness bug.
    rc, out = run("lam", 8, 8, "--level", 2, "--depth", 3, "--timeout", 120)
    assert rc == 1 and out.startswith("NO PROOF"), out
