"""White-win (breaker) known-answer controls.  Expected values come from the literature,
never from this tool's output.

Sources opened for these values:
  [HSP]  I. Halupczok, J.-C. Schlage-Puchta, "Achieving Snaky", Integers 7 (2007), #G02.
         Thm 1(3): "Snaky loses on an 8 x 8-board."  p.2: Harborth & Seemann showed
         "that Snaky loses on a 6 x 6-board".  Sec. 2: "Up to symmetry, there are 10 possible
         first moves for black" (a1 b1 c1 d1 b2 c2 d2 c3 d3 d4).
  [WIKI] Wikipedia, "Harary's generalized tic-tac-toe", oldid 1361205755 (read 2026-10-05):
         "the V-tromino is a loser on the 2x2 board"; the square tetromino is a paving loser
         ("Player 2 imagines that the infinite grid has been partitioned into domino tiles
         arranged like a wall of bricks"), citing Gardner (2001).
Board monotonicity (a Black win on n x n is a Black win on any larger board) turns an
8 x 8 loss into 7 x 7, 6 x 6 and 5 x 5 losses.
"""
import json

import pytest
from conftest import field


def prove_and_check(cli, tmp_path, *args):
    cert = tmp_path / "cert.json"
    rc, out = cli("white", *args, "--out", cert)
    assert rc == 0 and out.startswith("WHITE WINS"), out
    rc2, out2 = cli("check", cert)
    assert rc2 == 0 and out2.startswith("VALID white"), out2
    return out, json.loads(cert.read_text())


@pytest.mark.parametrize("n,src", [
    (5, "HSP Thm 1(3) + board monotonicity"),
    (6, "Harborth-Seemann, cited HSP p.2"),
    (7, "HSP Thm 1(3) + board monotonicity"),
    (8, "HSP Thm 1(3)"),
])
def test_snaky_loses(cli, tmp_path, n, src):
    out, cert = prove_and_check(cli, tmp_path, n, n, "--timeout", 300)
    assert cert["claim"] == "white" and cert["rows"] == n


def test_hsp_first_move_count_8x8(cli):
    # HSP Sec. 2 lists exactly these 10 first moves up to symmetry.
    rc, out = cli("reps", 8, 8)
    assert out.split() == "a1 b1 c1 d1 b2 c2 d2 c3 d3 d4".split()


@pytest.mark.parametrize("n", [5, 6, 7, 8, 9, 10])
def test_placement_count(cli, n):
    # Hand count: 8 distinct orientations (Snaky has no symmetry), each with a 5x2 or 2x5
    # bounding box, so (n-4)(n-1) translations each.
    rc, out = cli("info", n, n)
    assert field(out, "placements") == 8 * (n - 4) * (n - 1)
    assert field(out, "symmetries") == 8


def test_snaky_5x5_single_pairing(cli, tmp_path):
    # Cross-instrument (NOT literature): an earlier, independently encoded probe found a full
    # pairing on 5x5.  Depth 0 = a single paving leaf.
    out, cert = prove_and_check(cli, tmp_path, 5, 5, "--depth", 0)
    assert len(cert["nodes"]) == 1 and "pave" in cert["nodes"][0]


@pytest.mark.parametrize("n", [4, 6, 8])
def test_fatty_paving_loser(cli, tmp_path, n):
    # [WIKI] square tetromino is a paving (brick-wall domino) loser: one paving, depth 0.
    out, cert = prove_and_check(cli, tmp_path, n, n, "--shape", "O4", "--depth", 0)


def test_v_tromino_loses_2x2(cli, tmp_path):
    # [WIKI] "the V-tromino is a loser on the 2x2 board"
    prove_and_check(cli, tmp_path, 2, 2, "--shape", "V3")


@pytest.mark.parametrize("cell", ["a1", "b1", "b2", "c1", "c2", "c3", "d1"])
def test_hsp_easy_first_moves_8x8(cli, tmp_path, cell):
    # [HSP] Sec. 2.1: "If the first move of black is on one of a1, b1, b2, c1, c2, c3, then the
    # left of the following pavings gives a winning strategy for white.  If ... d1, the right
    # one" -- one White reply (stone 2 in the figures) followed by a single paving.  So each of
    # these must be provable at depth 1 (one reply + one paving leaf).
    cert = tmp_path / "c.json"
    rc, out = cli("white", 8, 8, "--first", cell, "--depth", 1, "--out", cert)
    assert rc == 0 and "depth=1" in out, out
    rc2, out2 = cli("check", cert)
    assert rc2 == 0, out2


@pytest.mark.parametrize("n,src", [
    (6, "Harborth-Seemann, cited HSP p.2"),
    (7, "HSP Thm 1(3) + board monotonicity"),
    (8, "HSP Thm 1(3)"),
])
def test_snaky_loses_pns_engine(cli, tmp_path, n, src):
    # Same literature controls, driven through the proof-number-search + kappa engine.
    out, cert = prove_and_check(cli, tmp_path, n, n, "--engine", "pns", "--timeout", 300)
    assert cert["claim"] == "white"


@pytest.mark.parametrize("cell", ["a1", "d1", "c3"])
def test_hsp_easy_first_moves_8x8_pns(cli, tmp_path, cell):
    # [HSP] Sec. 2.1 again (one reply + one paving), through the PNS engine.
    cert = tmp_path / "c.json"
    rc, out = cli("white", 8, 8, "--engine", "pns", "--first", cell, "--depth", 1, "--out", cert)
    assert rc == 0 and "depth=1" in out, out
    assert cli("check", cert)[0] == 0


def test_merge_first_moves_into_a_root_certificate(cli, tmp_path):
    # 7 x 7 has 10 first moves up to symmetry (the triangle a1..d4: 1 + 2 + 3 + 4 by hand).
    # Each is proved separately, then `merge` joins them under one root; the checker's R3
    # covers the other 39 first moves.  Teeth: leaving d4 out (cell 3*7 + 3 = 24) must fail.
    rc, out = cli("reps", 7, 7)
    reps = out.split()
    assert len(reps) == 10
    paths = []
    for c in reps:
        p = tmp_path / f"{c}.json"
        rc, out = cli("white", 7, 7, "--first", c, "--depth", 2, "--out", p)
        assert rc == 0, out
        paths.append(p)
    root = tmp_path / "root.json"
    rc, out = cli("merge", *paths, "--out", root)
    assert rc == 0 and out.startswith("merged 10 Black moves"), out
    rc, out = cli("check", root)
    assert rc == 0 and out.startswith("VALID white wins 7x7"), out
    cert = json.loads(root.read_text())
    assert cert["black"] == [] and cert["white"] == []
    assert len(cert["nodes"][cert["root"]]["moves"]) == 10
    bad = tmp_path / "bad.json"
    rc, out = cli("merge", *[p for p in paths if p.stem != "d4"], "--out", bad)
    assert rc == 0
    rc, out = cli("check", bad)
    assert rc == 1 and "no answer to Black move 24" in out, out


def test_sat_reset_still_proves_hsp_d4(cli, tmp_path):
    # [HSP] Thm 1(3) again: the 8 x 8 first move d4 is a White win.  --sat-reset 50 rebuilds
    # the SAT solver every 50 calls (d4 needs hundreds), so the proof must survive many resets.
    cert = tmp_path / "d4.json"
    rc, out = cli("white", 8, 8, "--first", "d4", "--depth", 5, "--sat-reset", 50, "--out", cert)
    assert rc == 0 and out.startswith("WHITE WINS"), out
    assert int(out.split("sat=")[1].split()[0]) > 100
    assert cli("check", cert)[0] == 0


def test_white_from_a_start_position(cli, tmp_path):
    # --black/--white start the search from a position, Black to move.  8 x 8 cells by hand:
    # d4 = row 3 col 3 = 27, e4 = 28.  The certificate must start there and check.
    cert = tmp_path / "p.json"
    rc, out = cli("white", 8, 8, "--black", "d4", "--white", "e4", "--depth", 4, "--out", cert)
    assert rc == 0 and out.startswith("WHITE WINS"), out
    c = json.loads(cert.read_text())
    assert c["black"] == [27] and c["white"] == [28]
    assert cli("check", cert)[0] == 0


def test_wide_root_beam_still_proves_hsp_d4(cli, tmp_path):
    # [HSP] 8 x 8 first move d4 is a White win; a wider beam on the top White level only adds
    # candidates there, so the proof must still be found and check.
    cert = tmp_path / "d4w.json"
    rc, out = cli("white", 8, 8, "--first", "d4", "--depth", 5, "--wide", 10, "--wide-levels", 1,
                  "--out", cert)
    assert rc == 0 and out.startswith("WHITE WINS"), out
    assert cli("check", cert)[0] == 0


def test_threat_zone_candidates_still_prove_hsp_d4(cli, tmp_path):
    # [HSP] 8 x 8 first move d4 is a White win.  With --zone, White's candidates at unforced
    # nodes come from the support of a Black lambda win after a White pass; the proof must still
    # be found and check.
    cert = tmp_path / "d4z.json"
    rc, out = cli("white", 8, 8, "--first", "d4", "--depth", 5, "--zone", "2,6,0.5",
                  "--zone-beam", 10, "--out", cert)
    assert rc == 0 and out.startswith("WHITE WINS"), out
    assert cli("check", cert)[0] == 0


def test_report_lists_the_open_and_proved_sublines(cli, tmp_path):
    # --report: partial results per position near the root.  [HSP] 8 x 8 first move d4 is a
    # White win.  The finished report must agree with the certificate: the root candidate marked
    # proved is the certificate's White reply, and under it no Black move is open or skipped.
    # The failed pass before it ("last") must show every root candidate it tried as open.
    cert, rep = tmp_path / "d4.json", tmp_path / "d4.report.json"
    rc, out = cli("white", 8, 8, "--first", "d4", "--depth", 5, "--out", cert, "--report", rep)
    assert rc == 0 and out.startswith("WHITE WINS"), out
    r = json.loads(rep.read_text())
    assert r["format"] == "snaky-white-report-v1" and r["status"] == "proved"
    reply = out.split("reply=")[1].split()[0]
    c = json.loads(cert.read_text())
    assert c["white"] == [int(reply[1:]) * 8 - 8 + "abcdefgh".index(reply[0])]
    root = r["nodes"]["d4"]
    assert [w for w, s in root["cands"].items() if s == "proved"] == [reply]
    under = r["nodes"][f"d4 {reply}"]
    assert under["moves"] and all(s in ("pave", "proved") for s, _ in under["moves"].values())
    assert r["last_iter"] == r["iter"] - 1
    assert set(r["last"]["d4"]["cands"].values()) == {"open"}


def test_report_is_written_when_no_proof(cli, tmp_path):
    rep = tmp_path / "r.json"
    rc, out = cli("white", 8, 8, "--first", "d4", "--depth", 2, "--report", rep)
    assert rc == 1 and out.startswith("NOT PROVED"), out
    r = json.loads(rep.read_text())
    assert r["status"] == "not proved" and set(r["nodes"]["d4"]["cands"].values()) == {"open"}


def test_white_beam_holds_distinct_replies_up_to_symmetry(cli, tmp_path):
    # After Black e5 (the centre) on 9 x 9 the position has the full 8-element symmetry group,
    # so by hand the White replies fall into orbits: e4 d5 e6 f5 (orthogonal neighbours), d4 f4
    # d6 f6 (diagonal), e3 c5 e7 g5, and so on.  A beam of 6 must hold 6 different orbits.
    rep = tmp_path / "r.json"
    rc, out = cli("white", 9, 9, "--first", "e5", "--depth", 1, "--report", rep)
    assert rc == 1, out
    cands = list(json.loads(rep.read_text())["nodes"]["e5"]["cands"])
    orbit = lambda c: tuple(sorted((abs(ord(c[0]) - ord("e")), abs(int(c[1:]) - 5))))
    assert len(cands) == 6 and len({orbit(c) for c in cands}) == 6, cands
