"""Black-win (maker) known-answer controls on small polyominoes.

Source opened: Wikipedia, "Harary's generalized tic-tac-toe", oldid 1361205755 (read
2026-10-05), table of the eleven winners with (b2, m2) "from Gardner (2001)" (M. Gardner,
"Harary's Generalized Ticktacktoe", The Colossal Book of Mathematics, pp. 493-503), plus:
  - "the V-tromino is ... a winner on the 3x3 board"
  - "the Z-tetromino is a non-economical winner on the 3x3 board, but an economical winner
    on the 5x5 board" (footnote: winner with m2 = 5 on 3x3, m1 = 4 on 5x5)
  - L-pentomino footnote: "the maker-breaker game is demonstrably winnable with (b=7, m=7)".
Wikipedia warns the table may describe the maker-MAKER game.  A maker-maker win is also a
maker-breaker win in at most as many moves, so the controls assert: Black wins on the b2 x b2
board within m2 moves.  Lower bounds (losses on smaller boards) are NOT asserted, because a
strong-game board number only upper-bounds the weak-game one.
"""
import json

import pytest
from conftest import field

CONTROLS = [
    # shape, board, m (move bound), Harary/Gardner name
    ("domino", 2, 2, "domino"),
    ("V3", 3, 3, "V-tromino"),
    ("I3", 4, 3, "I-tromino"),
    ("L4", 4, 4, "Elly"),
    ("T4", 5, 4, "Knobby"),
    ("Z4", 3, 5, "Tippy, non-economical on 3x3"),
    ("Z4", 5, 4, "Tippy, economical on 5x5"),
    ("I4", 7, 8, "Skinny"),
    ("N5", 6, 6, "N-pentomino"),
    ("Y5", 7, 9, "Y-pentomino"),
    ("L5", 7, 7, "L-pentomino (maker-breaker footnote)"),
]


@pytest.mark.parametrize("shape,n,m,name", CONTROLS)
def test_black_wins(cli, tmp_path, shape, n, m, name):
    cert = tmp_path / "cert.json"
    rc, out = cli("black", n, n, "--shape", shape, "--moves", m, "--timeout", 300, "--out", cert)
    assert rc == 0 and out.startswith("BLACK WINS"), out
    assert field(out, "moves") <= m
    rc2, out2 = cli("check", cert)
    assert rc2 == 0 and out2.startswith("VALID black"), out2
