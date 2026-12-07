"""src/cards.py: CardIndex.covers (Black-card lookup for White's search), on hand-built cards, plus
the real CLI (snaky white --cards) on the [HSP] 8 x 8 d4 control."""
import os
import subprocess
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))
import cards  # noqa: E402

SNAKE = cards.SNAKE
T = frozenset(SNAKE)


def m(names, C=9):
    out = 0
    for s in names.split(","):
        if s:
            out |= 1 << ((int(s[1:]) - 1) * C + ord(s[0]) - 97)
    return out


@pytest.fixture
def lib(monkeypatch):
    """Register hand-built libraries; CardIndex(..., cache=False) never touches disk."""
    def put(name, cardlist):
        monkeypatch.setitem(cards.LIBS, name, (lambda: cardlist, lambda: None))
    return put


def test_black_to_move_card(lib):
    lib("base", [(T - {(4, 1)}, T, "B")])          # a Snaky minus (4,1): Black completes it
    ix = cards.CardIndex(9, 9, libs=("base",), cache=False)
    assert ix.size == 320                           # 8 orientations x 40 translations, none dominated
    B = m("a1,b1,c1,d1,d2")
    assert ix.covers(B, 0) and ix.covers(B, m("i9"))
    assert not ix.covers(B, m("e2"))                # White on the missing cell
    assert not ix.covers(m("a1,b1,c1,d1"), 0)       # one more Black stone needed


def test_breaker_to_move_card_becomes_one_pattern_per_cell(lib):
    # Synthetic Sieben-kind card (lookup mechanics only): M = Snaky minus (4,1), R = Snaky.  Black to
    # move may supply any one cell of M as its move.
    lib("sit", [(T - {(4, 1)}, T, "W")])
    ix = cards.CardIndex(9, 9, libs=("sit",), cache=False)
    assert ix.covers(m("a1,b1,c1,d1"), 0)           # Black plays d2
    assert ix.covers(m("b1,c1,d1,d2"), 0)           # Black plays a1
    assert not ix.covers(m("a1,b1,c1"), 0)          # two cells of M missing
    assert not ix.covers(m("a1,b1,c1,d1"), m("d2"))  # the move cell is White's


def test_dominated_patterns_are_dropped(lib):
    # Card 2 needs a superset of card 1's Black stones and region: every placement of it is
    # dominated, so the index holds only card 1's 320 placements and answers the same.
    big = T | {(5, 1)}
    lib("two", [(T - {(4, 1)}, T, "B"), (T - {(4, 1)} | {(5, 1)}, big, "B")])
    ix = cards.CardIndex(9, 9, libs=("two",), cache=False)
    assert ix.size == 320
    # teeth: card 2 alone is kept (nothing dominates it) and is strictly weaker
    lib("one", [(T - {(4, 1)} | {(5, 1)}, big, "B")])
    ix2 = cards.CardIndex(9, 9, libs=("one",), cache=False)
    assert ix2.size > 0
    assert ix.covers(m("a1,b1,c1,d1,d2"), 0) and not ix2.covers(m("a1,b1,c1,d1,d2"), 0)


def test_explain_returns_the_pattern(lib):
    lib("base", [(T - {(4, 1)}, T, "B")])
    ix = cards.CardIndex(9, 9, libs=("base",), cache=False)
    a, s = ix.explain(m("a1,b1,c1,d1,d2"), 0)
    assert a == m("a1,b1,c1,d1,d2") and s == m("a1,b1,c1,d1,d2,e2")
    assert ix.explain(m("a1"), 0) is None


@pytest.mark.skipif(not os.path.exists(cards.OPENAI), reason="OpenAI #187 certificate not on disk")
def test_cli_cards_still_prove_hsp_d4(tmp_path):
    # [HSP] Thm 1(3): the 8 x 8 first move d4 is a White win.  --cards drops White candidates a
    # fitted Black card proves lost; the proof must still be found and check, and the screen must
    # actually have fired.
    cert = tmp_path / "d4c.json"
    snaky = os.path.join(ROOT, "snaky")
    p = subprocess.run([snaky, "white", "8", "8", "--first", "d4", "--depth", "5", "--cards", "openai",
                        "--out", str(cert)], capture_output=True, text=True, timeout=900)
    assert p.returncode == 0 and p.stdout.startswith("WHITE WINS"), p.stdout + p.stderr
    lost = [int(x.split("'card_lost': ")[1].split(",")[0].rstrip("}")) for x in p.stderr.splitlines()
            if "'card_lost': " in x]
    assert lost and max(lost) > 0
    assert subprocess.run([snaky, "check", str(cert)], capture_output=True).returncode == 0


def test_cli_cards_refuse_other_shapes():
    p = subprocess.run([os.path.join(ROOT, "snaky"), "white", "4", "4", "--shape", "L4", "--first", "a1",
                        "--cards", "openai"], capture_output=True, text=True, timeout=120)
    assert "needs the snaky shape" in p.stdout
