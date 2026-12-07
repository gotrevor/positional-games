"""kappa(P) = fewest extra White stones after which the free cells of P admit a paving
(disjoint pairs, every live placement contains a pair).  Every expected value below is worked
by hand in the comment next to it; none is captured from the tool.

Why it matters: Black stones only remove options, so in any White tree from P every paving
leaf holds >= kappa(P) White stones.  The PNS prover prunes nodes with kappa > depth left."""
import pytest
from conftest import field

CASES = [
    # (shape, R, C, black, white, kappa, hand argument)
    ("monomino", 2, 2, "", "", 4,
     "a 1-cell placement contains no pair, so every one of the 4 cells must be White"),
    ("domino", 1, 2, "", "", 0, "one placement {a1,b1}; pair it"),
    ("domino", 1, 2, "a1", "", 1, "the only placement has one free cell, so no pair fits: kill it"),
    ("domino", 1, 3, "", "", 1,
     "placements {a1,b1},{b1,c1} are their own only pairs and share b1; a stone on b1 kills both"),
    ("domino", 2, 2, "", "", 2,
     "4 dominoes; a stone kills the 2 through it, the other 2 share a cell, so one stone is "
     "not enough; a1+b2 kill all 4"),
    ("domino", 2, 2, "", "a1", 1, "same picture with one stone already placed"),
    ("V3", 2, 2, "", "", 0,
     "pairs {a1,b1},{a2,b2}: each 3-cell V omits one cell and keeps one whole row"),
    ("V3", 2, 2, "a1", "", 1,
     "V omitting b1 = {a1,a2,b2} needs {a2,b2}; V omitting a2 = {a1,b1,b2} needs {b1,b2}; "
     "they share b2, so no paving; White b2 kills 3 V's and {b1,a2} pairs the last"),
    ("I3", 1, 3, "b1", "", 0, "the single placement keeps the free pair {a1,c1}"),
    ("I3", 1, 3, "a1,b1", "", 1, "one free cell left in the only placement"),
    ("O4", 3, 3, "", "", 0,
     "pairs a1-a2 (SW square), b1-c1 (SE), a3-b3 (NW), c2-c3 (NE), pairwise disjoint"),
    ("snaky", 2, 5, "a1,b1,c1,d1,d2", "", 1,
     "the 4 placements on 2x5 are P1=a1 b1 c1 d1 d2 e2, P2=a2 b2 c2 d2 d1 e1, "
     "P3=b1 c1 d1 e1 a2 b2, P4=b2 c2 d2 e2 a1 b1.  P1 has one free cell (e2), so a stone "
     "must go in P1; e2 also kills P4, and pair a2-b2 lies in both P2 and P3"),
]


@pytest.mark.parametrize("shape,R,C,black,white,kappa,why",
                         CASES)
def test_kappa_hand_values(cli, shape, R, C, black, white, kappa, why):
    args = ["kappa", R, C, "--shape", shape]
    if black:
        args += ["--black", black]
    if white:
        args += ["--white", white]
    rc, out = cli(*args)
    assert rc == 0, out
    assert field(out, "kappa") == kappa, (why, out)


def test_kappa_black_already_won(cli):
    # A monomino on a Black cell is already a Black win; kappa is undefined there.
    rc, out = cli("kappa", 1, 3, "--shape", "monomino", "--black", "b1")
    assert rc == 1 and "BLACK HAS WON" in out
