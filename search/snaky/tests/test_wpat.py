"""src/wpat.py: White-pattern mining, strategy scoring and Black-vs-fixed-White duels."""
import json
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WPAT = os.path.join(ROOT, "src", "wpat.py")


def _labels(tmp_path):
    # one split point: Black h8 g8, White h7; replies f8 (resists), i8 and e8 (proved)
    rows = []
    for w, proved in (("f8", False), ("i8", True), ("e8", True)):
        rows.append({"key": f"x{w}", "point": "Bh8-Wh7", "d": "g8", "w": w,
                     "B": [111, 112], "W": sorted([97, (int(w[1:]) - 1) * 15 + "abcdefghijklmno".index(w[0])]),
                     "proved": proved})
    p = tmp_path / "labels.jsonl"
    p.write_text("".join(json.dumps(r) + "\n" for r in rows))
    return str(p)


def test_mine_base_rate(tmp_path):
    out = subprocess.run([WPAT, "mine", _labels(tmp_path)], capture_output=True, text=True, check=True).stdout
    assert "1 groups with a resister; base resist rate 0.333" in out


def test_duel_white_opens_h7(tmp_path):
    # Every first White move touching h8 has equal potential by symmetry; ties go to the lowest
    # cell index, and h7 (97) < g8 (111) < i8 (113) < h9 (127).
    cache = tmp_path / "cache"
    cache.mkdir()
    out = subprocess.run([WPAT, "duel", "touch4", "--black", "h8", "--depth", "1", "--width", "2",
                          "--labels", _labels(tmp_path), "--cache", str(cache)],
                         capture_output=True, text=True, check=True).stdout
    assert out.startswith("White opens h7")
    assert "depth 1: none" in out


def test_duel_cache_hit_is_a_win(tmp_path):
    # Plant a certificate name for (Black h8 g8, White h7 f8): Black reaches it at depth 1 when
    # the strategy answers g8 with f8.
    cache = tmp_path / "cache"
    cache.mkdir()
    (cache / "Bg8_h8-Wf8_h7.json").write_text("{}")
    out = subprocess.run([WPAT, "duel", "touch4", "--black", "h8", "--white", "h7", "--depth", "1",
                          "--width", "12", "--labels", _labels(tmp_path), "--cache", str(cache)],
                         capture_output=True, text=True, check=True).stdout
    assert "depth 1: WIN g8 f8 cache" in out or "depth 1: WIN i8 j8 cache" in out  # or its mirror
