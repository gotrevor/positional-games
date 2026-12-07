"""src/oai.py: OpenAI's 21-move Snaky strategy as a move hint (needs their certificate)."""
import os
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OAI = os.path.join(ROOT, "src", "oai.py")
CERT = os.environ.get("SNAKY_OAI_CERT", "certificate.txt")
pytestmark = pytest.mark.skipif(not os.path.exists(CERT), reason="OpenAI certificate not cloned")


def hint(*args):
    return subprocess.run([OAI, "hint", *args], capture_output=True, text=True, check=True).stdout.strip()


def test_empty_board_opens_at_center():
    # Their verifier asserts the final card's line starts "727 88": pivot (8, 8) on 0..16,
    # which is our h8 on 0..14 (shift by one).
    assert hint() == "h8"


def test_off_strategy_position_has_no_hint():
    # Their first Maker move is the center; a position whose only Black stone is h9 is not on
    # any line of the strategy under a symmetry fixing h8.
    assert hint("--black", "h9", "--white", "h7") == "none"


def test_white_to_move_has_no_hint():
    assert hint("--black", "h8") == "none"


def test_hint_on_13x13_is_the_15x15_hint_translated():
    # Their pivot (8, 8) sits at our centre on any odd board, so a position and its translate
    # by (-1, -1) from 15x15 to 13x13 get translated hints: empty -> h8 / g7, and the
    # 15x15 answer to the touching reply h7 (i8, the column-h mirror of g8) becomes h7.
    assert hint("--n", "13") == "g7"
    assert hint("--black", "h8", "--white", "h7") == "i8"
    assert hint("--n", "13", "--black", "g7", "--white", "g6") == "h7"
    # Off the strategy (first stone not at the centre): no hint, as on 15x15.
    assert hint("--n", "13", "--black", "h7", "--white", "h6") == "none"
