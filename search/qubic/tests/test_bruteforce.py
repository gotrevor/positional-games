"""Cross-check the solver against plain minimax on random late-game positions.

Each position has few empty cells, so exhaustive search here (no symmetry, no threat search, no
pairing rule) gives the exact answer to "does X force a win?".  Disagreement in either direction
means an unsound proof or an unsound disproof.  The pairing rule fires often this late, so this is
the known-answer control for the solver's NOT_XWIN verdicts.
"""
import random
import subprocess
from functools import lru_cache
from pathlib import Path

BIN = Path(__file__).resolve().parent.parent / "target" / "release" / "qubic"


def idx(x, y, z):
    return 16 * z + 4 * y + x


def lines():
    import itertools
    out = set()
    for p in itertools.product(list(range(4)) + ["+", "-"], repeat=3):
        if all(isinstance(c, int) for c in p):
            continue
        out.add(sum(1 << idx(*[c if isinstance(c, int) else (k if c == "+" else 3 - k) for c in p]) for k in range(4)))
    return sorted(out)


LINES = lines()


def won(b):
    return any(b & l == l for l in LINES)


@lru_cache(maxsize=None)
def x_wins(x, o):
    """Exact: can X force a completed line?  X moves when counts are equal."""
    empty = [c for c in range(64) if not (x | o) >> c & 1]
    if not empty:
        return False
    if bin(x).count("1") == bin(o).count("1"):
        return any(won(x | 1 << c) or x_wins(x | 1 << c, o) for c in empty)
    return all(not won(o | 1 << c) and x_wins(x, o | 1 << c) for c in empty)


def random_position(rng, n_empty):
    while True:
        cells = list(range(64))
        rng.shuffle(cells)
        filled = cells[: 64 - n_empty]
        nx = (len(filled) + 1) // 2
        xs, os_ = filled[:nx], filled[nx:]
        x = sum(1 << c for c in xs)
        o = sum(1 << c for c in os_)
        if not won(x) and not won(o):
            moves = []
            for i in range(len(filled)):
                moves.append(xs[i // 2] if i % 2 == 0 else os_[i // 2])
            return x, o, ",".join(map(str, moves))


def test_solver_agrees_with_minimax():
    rng = random.Random(20261008)
    cases = [random_position(rng, rng.choice([7, 8, 9, 10])) for _ in range(300)]
    inp = "\n".join(m for _, _, m in cases) + "\n"
    out = subprocess.run([str(BIN), "batch"], input=inp, capture_output=True, text=True, timeout=900).stdout.split()
    assert len(out) == len(cases)
    wins = 0
    for (x, o, m), v in zip(cases, out):
        truth = x_wins(x, o)
        wins += truth
        assert v == ("XWIN" if truth else "NOT_XWIN"), m
    # Both verdicts must be exercised, or the test has no teeth.
    assert 20 < wins < len(cases) - 20, wins


def test_pairing_rule_is_sound():
    # Whenever the pairing rule claims O holds (X to move), exact minimax must agree X cannot win.
    # Positions with even stone counts only (X to move), 8-12 empties so the rule fires often.
    rng = random.Random(41)
    cases = []
    while len(cases) < 400:
        x, o, m = random_position(rng, rng.choice([8, 10, 12]))
        threat = any(l & o == 0 and bin(l & x).count("1") == 3 for l in LINES)
        if bin(x).count("1") == bin(o).count("1") and not threat:
            cases.append((x, o, m))
    inp = "\n".join(m for _, _, m in cases) + "\n"
    out = subprocess.run([str(BIN), "batch", "--pairing"], input=inp, capture_output=True, text=True, timeout=900).stdout.split()
    assert len(out) == len(cases)
    fired = 0
    for (x, o, m), v in zip(cases, out):
        if v == "O_HOLDS":
            fired += 1
            assert not x_wins(x, o), m
    assert fired >= 30, fired
    # And the rule is not vacuous the other way: some X wins exist in this sample.
    assert sum(x_wins(x, o) for x, o, _ in cases) >= 5
