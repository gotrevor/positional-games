import os
import re
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SNAKY = os.path.join(ROOT, "snaky")


def run(*args, timeout=900):
    """Drive the real CLI via subprocess.  Returns (exit code, stdout)."""
    p = subprocess.run([SNAKY, *map(str, args)], capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout


def field(out, name):
    m = re.search(rf"\b{name}=(\d+)", out)
    return int(m.group(1)) if m else None


@pytest.fixture
def cli():
    return run
