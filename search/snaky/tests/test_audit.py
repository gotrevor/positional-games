"""snaky white --audit: at White nodes whose whole beam failed, try every other reply and record
the rank of the first winner.  Control: on 8 x 8 the first move d3 is not proved through depth 5 at
beam 1, but with the audit at depth <= 3 it proves at depth 3, rescued once at d = 3 by the reply
ranked 2nd (rank index 1) - the beam cut, not the depth, was what failed."""
import json
import os
import re
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SNAKY = os.path.join(ROOT, "snaky")


def run(*args):
    return subprocess.run([SNAKY, "white", "8", "8", "--first", "d3", "--beam", "1", *args],
                          capture_output=True, text=True, timeout=600)


def audit_stats(stderr):
    got = re.findall(r"'audit': (\{[^}]*\})", stderr)
    return eval(got[-1]) if got else {}


def test_beam_one_alone_fails():
    p = run("--depth", "5")
    assert p.stdout.startswith("NOT PROVED"), p.stdout + p.stderr
    assert audit_stats(p.stderr) == {}


def test_audit_rescues_and_certificate_checks(tmp_path):
    cert = tmp_path / "d3.json"
    p = run("--depth", "5", "--audit", "3", "--out", str(cert))
    assert p.stdout.startswith("WHITE WINS 8x8 snaky depth=3 first=d3"), p.stdout + p.stderr
    a = audit_stats(p.stderr)
    assert a.get("d3:r1") == 1
    assert not any(k.startswith("d1:") for k in a)      # d = 1 is never audited: no depth below it
    assert subprocess.run([SNAKY, "check", str(cert)], capture_output=True).returncode == 0


def test_audit_logged_from_a_start_position():
    # --black/--white runs log the audit counts after each depth (the 9 x 9 wall runs use this
    # mode).  The 8 x 8 position Black d3 / White e3 is the d3 run one move in.
    p = subprocess.run([SNAKY, "white", "8", "8", "--black", "d3", "--white", "e3", "--beam", "1",
                        "--depth", "2", "--audit", "2"], capture_output=True, text=True, timeout=600)
    assert re.search(r"^  audit \{", p.stderr, re.M), p.stdout + p.stderr


def test_audit_dump_records_the_rescue(tmp_path):
    dump = tmp_path / "rescues.jsonl"
    p = run("--depth", "5", "--audit", "3", "--audit-dump", str(dump))
    assert p.stdout.startswith("WHITE WINS"), p.stdout + p.stderr
    recs = [json.loads(x) for x in dump.read_text().splitlines()]
    assert len(recs) == 1
    r = recs[0]
    assert (r["d"], r["rank"], r["rows"], r["cols"]) == (3, 1, 8, 8)
    assert r["order"][r["rank"]] == r["w"] and r["w"] != r["b"]
    assert r["B"] >> r["b"] & 1 and not r["W"] >> r["w"] & 1
