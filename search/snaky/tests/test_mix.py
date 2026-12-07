"""snaky white --mix K: K beam slots go to the best replies by live threat score.  Control: on
8 x 8, first move d3, a beam of one by the core order is unproved through depth 5
(tests/test_audit.py), while a beam of one by threat score alone proves it at depth 3."""
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SNAKY = os.path.join(ROOT, "snaky")


def test_threat_beam_of_one_proves_d3(tmp_path):
    cert = tmp_path / "d3.json"
    p = subprocess.run([SNAKY, "white", "8", "8", "--first", "d3", "--depth", "5", "--beam", "1", "--mix", "1",
                        "--out", str(cert)], capture_output=True, text=True, timeout=600)
    assert p.stdout.startswith("WHITE WINS 8x8 snaky depth=3 first=d3"), p.stdout + p.stderr
    assert subprocess.run([SNAKY, "check", str(cert)], capture_output=True).returncode == 0


def test_mix_never_exceeds_the_beam():
    # --mix larger than the beam is the whole beam by threat score: still a beam of one
    p = subprocess.run([SNAKY, "white", "8", "8", "--first", "d3", "--depth", "3", "--beam", "1", "--mix", "4"],
                       capture_output=True, text=True, timeout=600)
    assert p.stdout.startswith("WHITE WINS 8x8 snaky depth=3"), p.stdout + p.stderr
