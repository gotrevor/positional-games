"""Drives the real `qubic` CLI and checks hand-computed and literature numbers."""
import os
import re
import subprocess
from pathlib import Path

import pytest

BIN = Path(__file__).resolve().parent.parent / "target" / "release" / "qubic"


def run(*args, timeout=600):
    r = subprocess.run([str(BIN), *args], capture_output=True, text=True, timeout=timeout)
    assert r.returncode == 0, r.stderr
    return r.stdout


def test_geometry_matches_allis():
    out = run("info")
    assert "lines 76" in out  # 48 rows + 24 plane diagonals + 4 space diagonals
    assert "group 192" in out  # Allis 1994 §4.2
    orbits = re.findall(r"orbit size (\d+) degree (\d+)", out)
    assert sorted(orbits) == [("16", "7"), ("48", "4")]  # 7-cubes and 4-cubes


def test_opening_7cube_has_12_replies():
    # Allis 1994 fig 4.3: after a 7-cube opening black has 12 distinct answers.
    out = run("solve", "0", "--split", "--max-tt", "1")
    assert out.splitlines()[0] == "split 12 canonical children (AND node)"


def test_opening_4cube_has_23_replies():
    # Regression (computed by this tool, not from the literature).
    out = run("solve", "1", "--split", "--max-tt", "1")
    assert out.splitlines()[0] == "split 23 canonical children (AND node)"


def test_eval_immediate_win():
    # X on 0,1,2 with 3 open, X to move.
    out = run("eval", "0,16,1,17,2,18")
    assert "to_move X" in out and "eval XWIN" in out


def test_eval_o_double_threat():
    # O holds 16,17,18 (threat 19) and 32,33,34 (threat 35); X (0,5,10... scattered) to move, no X threat.
    out = run("eval", "0,16,5,17,40,18,58,32,27,33,47,34")
    assert "to_move X" in out and "eval NOT_XWIN" in out


def test_eval_x_double_threat_o_to_move():
    # X: 0,1,2 (threat 3) and 16,32,48 (threat... 0,16,32,48 column) -> two threats, O to move.
    out = run("eval", "0,5,1,6,2,9,16,10,32")
    assert "to_move O" in out and "eval XWIN" in out


def test_eval_quiet_position_unknown():
    out = run("eval", "0")
    assert "to_move O" in out and "eval UNKNOWN" in out


@pytest.mark.skipif(not os.environ.get("QUBIC_SLOW"), reason="~50 s; set QUBIC_SLOW=1")
def test_allis_hardest_subtree_is_x_win():
    # Allis 1994 §4.5.2: <0,3;1,7> is one of the two hardest 4-ply positions; X wins.
    out = run("solve", "0,1,3,7")
    assert out.startswith("result XWIN")


TOOLS = Path(__file__).resolve().parent.parent / "tools"
CHECKERS = [TOOLS / "check_cert.py", TOOLS / "check_cert"]  # independent Python and C replays
FIXTURE = "0,1,3,7,2,12"  # inside Allis's hard subtree <0,3;1,7>; proves in ~1 s


@pytest.fixture(params=CHECKERS, ids=["py", "c"])
def checker(request):
    return request.param


def check(checker, cert, moves):
    return subprocess.run([str(checker), str(cert), moves], capture_output=True, text=True, timeout=600)


@pytest.fixture(scope="module")
def cert(tmp_path_factory):
    path = tmp_path_factory.mktemp("cert") / "cert.txt"
    out = run("solve", FIXTURE, "--export", str(path))
    assert out.startswith("result XWIN")
    return path


def test_certificate_checks_valid(checker, cert):
    r = check(checker, cert, FIXTURE)
    assert r.returncode == 0, r.stdout + r.stderr
    n = sum(1 for _ in open(cert))
    assert f"dictionary entries used {n} of {n}" in r.stdout


def test_checker_rejects_missing_entry(checker, cert, tmp_path):
    lines = open(cert).read().splitlines()
    bad = tmp_path / "bad.txt"
    bad.write_text("\n".join(lines[1:]) + "\n")  # drop the root's entry
    r = check(checker, bad, FIXTURE)
    assert r.returncode == 1 and "INVALID: no move" in r.stdout


def test_checker_rejects_occupied_move(checker, cert, tmp_path):
    lines = open(cert).read().splitlines()
    x, o, _ = lines[0].split()
    occupied = (int(x, 16) & -int(x, 16)).bit_length() - 1
    bad = tmp_path / "bad.txt"
    bad.write_text("\n".join([f"{x} {o} {occupied}"] + lines[1:]) + "\n")
    r = check(checker, bad, FIXTURE)
    assert r.returncode == 1 and "INVALID: occupied move" in r.stdout


def test_checker_rejects_junk_strategy(checker, cert, tmp_path):
    # Every X move replaced by the lowest empty cell: X stops playing the strategy.
    out = []
    for line in open(cert).read().splitlines():
        x, o, _ = line.split()
        occ = int(x, 16) | int(o, 16)
        low = next(c for c in range(64) if not occ >> c & 1)
        out.append(f"{x} {o} {low}")
    bad = tmp_path / "bad.txt"
    bad.write_text("\n".join(out) + "\n")
    r = check(checker, bad, FIXTURE)
    assert r.returncode == 1 and "INVALID" in r.stdout
