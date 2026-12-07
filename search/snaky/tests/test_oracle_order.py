"""snaky white --oracle MODEL: the learned linear order over src/wfeat.py features.  Hand-built
models reproduce the two orders it mixes, on the 8 x 8 d3 control at beam 1: weight on the threat
rank only proves at depth 3 (like --mix 1); weight on the core rank only does not prove through
depth 5 (like the plain core order)."""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SNAKY = os.path.join(ROOT, "snaky")
sys.path.insert(0, os.path.join(ROOT, "src"))
import wfeat  # noqa: E402


def model(tmp_path, prefix):
    w = [0.0] * wfeat.F
    for r in range(7):
        w[wfeat.NAMES.index(f"{prefix}{r}")] = -float(r)      # rank 0 best
    p = tmp_path / f"{prefix}.json"
    p.write_text(json.dumps({"names": wfeat.NAMES, "w": w}))
    return str(p)


def run(m, depth):
    return subprocess.run([SNAKY, "white", "8", "8", "--first", "d3", "--depth", str(depth), "--beam", "1",
                           "--oracle", m], capture_output=True, text=True, timeout=600)


def test_threat_rank_model_proves(tmp_path):
    p = run(model(tmp_path, "trank"), 5)
    assert p.stdout.startswith("WHITE WINS 8x8 snaky depth=3 first=d3"), p.stdout + p.stderr


def test_core_rank_model_fails(tmp_path):
    p = run(model(tmp_path, "crank"), 5)
    assert p.stdout.startswith("NOT PROVED"), p.stdout + p.stderr


def test_model_must_match_features(tmp_path):
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"names": ["x"], "w": [1.0]}))
    p = run(str(bad), 3)
    assert p.returncode != 0 and "model features differ" in p.stderr
