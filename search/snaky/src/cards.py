"""Black card libraries fitted onto an R x C board: a fast "this position is a known Black win" test
for White's search (search only; every certificate still goes through checker/check.py).

A card says Black wins from any position containing its pattern.  Three libraries, each read with
its own semantics:

  ours    a snaky-cards-v1 file ($SNAKY_OURS_CARDS; not included here): (A, S, move, h).
          Black owns A, White owns nothing in S, Black to move: Black wins.
  openai  github.com/openai/math #187 certificate.txt: (A, T, h), same reading with T for S
          (Maker to move; base cards are a Snaky minus one cell).
  sieben  Sieben's proof-sequence-20.html.gz (github.com/nandorsieben/Snaky) situations (M, R, k): Maker owns M, Breaker to move,
          White owns nothing in R.  For Black to move this becomes one pattern per cell m of M:
          A = M - {m}, S = R + M (Black plays m; m is in S, so it is free).

Every card is placed on the board under the 8 symmetries and every translation that keeps its
whole region on the board (a cell off the board is not available to Black).  A placed pattern
(A, S) covers a Black-to-move position (B, W) when A <= B and S misses W.  Patterns dominated by
another (A' <= A and S' <= S) are dropped; the reduced set is cached on disk.

    CardIndex(R, C, libs=("ours", "openai", "sieben")).covers(B, W) -> bool

Index: each pattern is filed under three of its A cells (the least-loaded triple; all of A when
|A| < 3), so a lookup enumerates the 3-subsets of B's cells and tests a short bucket each.
"""
from __future__ import annotations

import gzip
import hashlib
import itertools
import json
import os
import pickle
import re
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OURS = os.environ.get("SNAKY_OURS_CARDS", "snaky-15x15-cards.json")
# A clone of github.com/openai/math: preprints/Snaky-in-21-Maker-moves-September-25-2026/verification/certificate.txt
OPENAI = os.environ.get("SNAKY_OAI_CERT", "certificate.txt")
# A clone of github.com/nandorsieben/Snaky: Snaky/proof-sequence-20.html.gz
SIEBEN = os.environ.get("SIEBEN_PS", "proof-sequence-20.html.gz")
CACHE = os.environ.get("SNAKY_CARDS_CACHE", os.path.expanduser("~/.cache/snaky-cards"))
SNAKE = [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)]
VERSION = 2          # bump when fitting / reduction semantics change (part of the cache key)


# ---- libraries: lists of (A, S, kind); kind "B" = Black to move, "W" = Breaker to move ---------

def load_ours(path=OURS):
    d = json.load(open(path))
    return [(frozenset(map(tuple, c["A"])), frozenset(map(tuple, c["S"])), "B") for c in d["cards"]]


def load_openai(path=OPENAI):
    """Expand certificate.txt into (A, T) per card, with the arithmetic of their
    verify_certificate.py: A = (U A_i  +  n T_i) - {p}, T = {p} + U T_i."""
    sym = "0123456789ABCDEFG"
    TT = [set(SNAKE) for _ in SNAKE]
    AA = [t - {p} for t, p in zip(TT, SNAKE)]

    def point(x):
        return tuple(sym.index(c) for c in x)

    def ref(tok):
        parts = tok.split(":")
        j = int(parts[0])
        s, dx, dy = (0, 0, 0) if len(parts) == 1 else (int(parts[1][0]), *point(parts[1][1:]))

        def put(P):
            Q = set()
            for x, y in P:
                if s & 2:
                    x = -x
                if s & 4:
                    y = -y
                if s & 1:
                    x, y = y, x
                Q.add((x + dx, y + dy))
            return Q
        return put(AA[j]), put(TT[j])

    def expr(it):
        p = point(next(it))
        aa, tt = [], []
        while True:
            w = next(it)
            if w == ")":
                break
            a, t = expr(it) if w == "(" else ref(w)
            aa.append(a)
            tt.append(t)
        return (set.union(*aa) | set.intersection(*tt)) - {p}, set.union({p}, *tt)

    for line in open(path).read().strip().splitlines():
        words = line.replace("(", " ( ").replace(")", " ) ").split()
        it = iter(words + [")"])
        assert int(next(it)) == len(AA)
        a, t = expr(it)
        AA.append(a)
        TT.append(t)
    return [(frozenset(a), frozenset(t), "B") for a, t in zip(AA, TT)]


def load_sieben(path=SIEBEN):
    """Situations (Maker cells, labelled region cells, depth) from Sieben's HTML."""
    raw = open(path, "rb").read()
    h = (gzip.decompress(raw) if path.endswith(".gz") else raw).decode()
    pt = re.compile(r"M([\d.]+) ([\d.]+)h")
    out = []
    for m in re.finditer(r'<figure id="s-(\d+)".*?</figure>', h, re.S):
        f = m.group(0)
        maker, region = set(), set()
        for d in re.findall(r'<path class="maker" d="([^"]*)"', f):
            maker |= {(int(float(x)), int(float(y))) for x, y in pt.findall(d)}
        for a in re.finditer(r'<a href="#s-(\d+)"[^>]*>(.*?)</a>', f, re.S):
            for d in re.findall(r'class="cell" d="([^"]*)"', a.group(2)):
                region |= {(int(float(x)), int(float(y))) for x, y in pt.findall(d)}
        out.append((frozenset(maker), frozenset(region | maker), "W"))
    return out


LIBS = {"ours": (load_ours, lambda: OURS), "openai": (load_openai, lambda: OPENAI),
        "sieben": (load_sieben, lambda: SIEBEN)}


# ---- placing cards on the board ---------------------------------------------------------------

def orient(pts, s):
    out = []
    for x, y in pts:
        if s & 1:
            x, y = y, x
        if s & 2:
            x = -x
        if s & 4:
            y = -y
        out.append((x, y))
    return out


def fit(cards, R, C):
    """[(Amask, Smask, kind, card index)], distinct, for every placement of every card on R x C
    (cell = row * C + col, with a card's (x, y) = (col, row))."""
    out, seen = [], set()
    for ci, (A, S, kind) in enumerate(cards):
        A, S = list(A), list(S)
        for s in range(8):
            a, r = orient(A, s), orient(S, s)
            xs, ys = [p[0] for p in r], [p[1] for p in r]
            x0, y0 = min(xs), min(ys)
            w, h = max(xs) - x0 + 1, max(ys) - y0 + 1
            if w > C or h > R:
                continue
            for dx in range(-x0, C - w - x0 + 1):
                for dy in range(-y0, R - h - y0 + 1):
                    am = sm = 0
                    for x, y in a:
                        am |= 1 << ((y + dy) * C + x + dx)
                    for x, y in r:
                        sm |= 1 << ((y + dy) * C + x + dx)
                    if (am, sm, kind) not in seen:
                        seen.add((am, sm, kind))
                        out.append((am, sm, kind, ci))
    return out


def black_patterns(placed):
    """Black-to-move (A, S) pairs: kind B as is, kind W one per cell of M (that cell is Black's move)."""
    out = set()
    for am, sm, kind, _ in placed:
        if kind == "B":
            out.add((am, sm))
        else:
            x = am
            while x:
                low = x & -x
                out.add((am & ~low, sm))
                x ^= low
    return out


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


class CardIndex:
    def __init__(self, R: int, C: int, libs=("ours", "openai", "sieben"), cache: bool = True, log=None):
        self.R, self.C, self.N = R, C, R * C
        self.libs = tuple(libs)
        t0 = time.time()
        pats = self._load_cache() if cache else None
        if pats is None:
            raw = set()
            for lib in self.libs:
                raw |= black_patterns(fit(LIBS[lib][0](), R, C))
            pats = self._reduce(raw)
            if cache:
                self._save_cache(pats)
        self.buckets = {}
        for a, s in pats:
            self._add(a, s)
        self.size = len(pats)
        if log:
            log(f"cards {'+'.join(self.libs)}: {self.size} patterns on {R} x {C} ({time.time() - t0:.1f}s)")

    # bucket key: some three cells of A (all of A when |A| < 3).  A lookup tries every 3-subset of
    # Black's stones, so any three cells of A work; the least-loaded triple keeps buckets short
    # (the three lowest cells would pile compact cards into a few buckets of ~14K).
    def _add(self, a, s):
        cs = bits(a)
        if len(cs) <= 3:
            k = tuple(cs)
        else:
            get = self.buckets.get
            k = min(itertools.combinations(cs, 3), key=lambda t: len(get(t, ())))
        self.buckets.setdefault(k, []).append((a, s))

    def _reduce(self, raw):
        """Drop patterns dominated by a kept one (A' <= A and S' <= S), smallest first."""
        self.buckets = {}
        kept = []
        full = (1 << self.N) - 1
        for a, s in sorted(raw, key=lambda p: (bin(p[0]).count("1"), bin(p[1]).count("1"))):
            if not self.covers(a, full & ~s):
                self._add(a, s)
                kept.append((a, s))
        return kept

    def covers(self, B: int, W: int) -> bool:
        """True when a placed card proves Black (to move) wins from (B, W)."""
        cells = bits(B)
        get = self.buckets.get
        for k in itertools.chain(((),), ((c,) for c in cells), itertools.combinations(cells, 2),
                                 itertools.combinations(cells, 3)):
            bk = get(k)
            if bk:
                for a, s in bk:
                    if not (a & ~B) and not (s & W):
                        return True
        return False

    def explain(self, B: int, W: int):
        """The first covering (A, S) pattern, or None (for reports and tests)."""
        cells = bits(B)
        for k in itertools.chain(((),), ((c,) for c in cells), itertools.combinations(cells, 2),
                                 itertools.combinations(cells, 3)):
            for a, s in self.buckets.get(k, ()):
                if not (a & ~B) and not (s & W):
                    return a, s
        return None

    # ---- disk cache, keyed by board, libraries, their file contents and VERSION -------------
    def _key(self):
        h = hashlib.sha256(f"v{VERSION} {self.R}x{self.C} {','.join(self.libs)}".encode())
        for lib in self.libs:
            with open(LIBS[lib][1](), "rb") as f:
                h.update(hashlib.sha256(f.read()).digest())
        return h.hexdigest()[:16]

    def _path(self):
        return os.path.join(CACHE, f"{self.R}x{self.C}-{'+'.join(self.libs)}-{self._key()}.pkl")

    def _load_cache(self):
        try:
            with open(self._path(), "rb") as f:
                return pickle.load(f)
        except (OSError, EOFError, pickle.UnpicklingError):
            return None

    def _save_cache(self, pats):
        os.makedirs(CACHE, exist_ok=True)
        tmp = self._path() + f".{os.getpid()}.tmp"
        with open(tmp, "wb") as f:
            pickle.dump(pats, f, protocol=pickle.HIGHEST_PROTOCOL)
        os.replace(tmp, self._path())
