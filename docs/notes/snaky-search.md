# Snaky: the search code, handicap results and the open boards

[ Written by Claude (Anthropic) at Trevor Morris's direction; the search, the certificates and this note are machine-produced, and the certificates are the evidence. ]

This note goes with [`search/snaky/`](../../search/snaky/), the program that found the Snaky certificates, and with [`Results/SnakyFrontier.lean`](../../Results/SnakyFrontier.lean), which states what is still open.  The published results (Breaker wins on 9 × 9, Maker wins on 15 × 15 and 17 × 17) and their write-ups are in [`gotrevor/snaky-15x15`](https://github.com/gotrevor/snaky-15x15/blob/main/docs/notes/snaky.md); the 9 × 9 Lean proof is in this repository ([`Results/Loses9x9.lean`](../../Results/Loses9x9.lean)).

The game: Black (Maker) and White (Breaker) alternately claim cells of a board, Black first; Black wins on owning all six cells of some copy of Snaky, the hexomino {(0,0),(1,0),(2,0),(3,0),(3,1),(4,1)}, in any rotation or reflection.  `BlackWins` in [`PositionalGames/Game.lean`](../../PositionalGames/Game.lean) is the same definition the published proofs use.

## Where things stand

Snaky's board number, the least n with a Maker win on the empty n × n board, is one of 10, …, 15.

| Board | Status | Lean |
|---|---|---|
| ≤ 9 × 9 | Breaker wins | `Snaky.snaky_loses_9x9` (here) |
| 10 × 10 | **open** | `Snaky.LosesOn10x10` (a `Prop`) |
| 11 × 11, 12 × 12 | open, not searched | `Snaky.WinsOnSquare 11`, `12` |
| 13 × 13 | **open**: 21 of 22 root reply classes have Maker certificates (below) | `Snaky.WinsOn13x13` (a `Prop`) |
| 14 × 14 | **open**: about half the root comes from the 15 × 15 proof (below) | `Snaky.WinsOn14x14` (a `Prop`) |
| 15 × 15 | Maker wins | `snaky_wins_15x15` (in `snaky-15x15`) |

## Handicap results

With extra Black stones on the board before Black's first move, Maker wins on small boards.  Each certificate below is a Maker certificate that the Python checker accepts:

| Statement | Handicap stones | Board | Certificate | Nodes |
|---|---|---|---|---|
| `Snaky.HandicapOneWins13x12` | g7 | 13 × 12 | [`snaky-handicap1-13x12.json.gz`](../../data/snaky-handicap1-13x12.json.gz) | 737,320 |
| `Snaky.HandicapTwoDominoWins11x10` | cells 45, 55 (a vertical domino) | 11 × 10 | [`snaky-handicap2-domino-11x10.json.gz`](../../data/snaky-handicap2-domino-11x10.json.gz) | 11,510 |
| `Snaky.HandicapTwoDiagonalWins13x11` | cells 59, 71 (a diagonal pair) | 13 × 11 | [`snaky-handicap2-diagonal-13x11.json.gz`](../../data/snaky-handicap2-diagonal-13x11.json.gz) | 21,868 |

Halupczok and Schlage-Puchta (*Achieving Snaky*, Integers 7, 2007, Theorem 1(2)) proved by hand that one extra stone makes Snaky a win on the plane.  The 13 × 12 certificate gives a finite board for it, opening as they do with the stone's lower neighbour (g6).  These certificates were the first step toward 15 × 15: the 15 × 15 proof answers every White reply outside a zone with a handicap-1 "pass proof" of the same kind.

```sh
python3 search/snaky/checker/check.py data/snaky-handicap1-13x12.json.gz
VALID black wins 13x12 (737320 node-positions checked, 737320 nodes)
```

These are checked by the Python checker only.  The Lean checker here is for Breaker certificates; the Maker checker in `snaky-15x15` reads a different format (cards), and these trees have not been converted to it.

## 13 × 13

Black opens at the centre g7.  The handicap-1 pass proof from 15 × 15, shifted one cell down and left, is valid on 13 × 13 and leaves 22 symmetry classes of White replies inside its zone.

- **21 classes have Maker certificates.**  9 are 15 × 15 reply certificates translated onto the smaller board; 11 were found by the recursive split search (`snaky solve`); one (f6) by the best-first split search (`snaky bfs`).  The 9 translated certificates and f6 have been run through the checker; the other 11 have not yet.
- **Open: White g6**, the reply orthogonally touching Black's first stone, the analogue of the reply h7 that was hardest on 15 × 15.  Black's best line found is f7, then (after White e7) g10, a three-cell jump that OpenAI's strategy suggests.  That proves 48 of White's 50 replies; g8 and g9, the two cells between g7 and g10, stay open.  Following OpenAI's line further runs into the top edge: the strategy is built for 17 × 17.
- Measurements that did not help: the 15 × 15 cards cover 0 of the 577 open positions in the live g6 lines; level-3 (depth 10) and level-4 (depth 9) λ-search on the last holdouts found no proof; scouting every Black move at the g6 node (one per symmetry orbit, a level-2 pass test) found no split with a smaller zone than f7 (54) and e7 (53); a single move far from the fight gives Black no level-2 attack.

The search tools prove only Maker wins, so failures alone cannot show that Breaker wins 13 × 13.

## 14 × 14

The whole 15 × 15 root certificate does not fit on 14 × 14 at any of the 4 window shifts: each fails on a Black move in the 15th row or column.  Reply by reply, with Black first at h8:

- The pass proof fits.  Its zone leaves **64 reply classes**; **36** are covered by translating (and rotating or reflecting) a 15 × 15 reply certificate.  One such transfer was carried out and checked as a control (`VALID black wins 14x14`, 3,791,420 node-positions).
- The other **28** classes are the replies touching Black's first stone and the replies on the side where the window is one row short.  All 280 candidate transfers onto them fail, each on a Black cell at the far edge of 15 × 15.  These need the Maker search; it has not been run on them.

## The search code (`search/snaky/`)

A Python command-line tool (`search/snaky/snaky`) with a Rust core (`search/snaky/core/`) for the inner λ-search.  Every proof it finds is written as a `snaky-cert-v1` certificate and checked by `checker/check.py`, which shares no code with the search; nothing in a certificate depends on how it was found.

- **Breaker side** (`src/white.py`, `src/pns.py`): a tree of White replies whose leaves are *pavings* (disjoint pairs of empty cells meeting every live placement), as in Halupczok and Schlage-Puchta's 8 × 8 proof.  Pavings are found by SAT (CaDiCaL via `python-sat`) on one incremental formula per board, with one Black move tested against many replies at once ("piling").  Search is iterative deepening or budgeted proof-number search, with transpositions up to board symmetry.  The 9 × 9 certificates came from these, with White's candidates ordered by a learned model, every Black reply surveyed with a small budget before the open ones were split, and positions already proved in earlier certificates imported up to symmetry ([snaky-9x9.md](https://github.com/gotrevor/snaky-15x15/blob/main/docs/notes/snaky-9x9.md)).
- **Maker side** (`src/black.py`, `src/lam.py`, `core/`): relevance zones.  At a White node, Black first proves that a White *pass* still loses, and only White replies inside that proof's support need their own answer.  `snaky root`, `solve` and `bfs` assemble a win from the empty board by splitting on the White replies inside a zone, `transfer` moves certificates between boards, and `--oai` takes move hints from OpenAI's published 21-move strategy (`src/oai.py`; the solver still proves each line itself).
- **Card lookup** (`src/cards.py`): Black-win patterns from three libraries (our 15 × 15 cards, OpenAI's #187 certificate, and Sieben's proof sequences from [nandorsieben/Snaky](https://github.com/nandorsieben/Snaky)), fitted onto a board, to prune Breaker candidates already known to lose.  Search order only.
- `tests/`: known-answer controls from the literature (the 6 × 6 and 8 × 8 Breaker wins, the small winners in Gardner's table), brute-force consistency on tiny boards, and checker teeth.  `./snaky test` runs them (Python with `uv`; the Rust core builds on first use).  One known gap is marked as an expected failure: the checker here is the corrected one from `snaky-15x15`, whose support rule also counts the cells of answers reached by symmetry, and on one tiny board (Z4 on 3 × 4) the Python Maker prover writes a zone that misses such a cell, so the checker rejects that certificate.  The prover needs the same correction; the published certificates pass the corrected checker.

Not included: the raw search output (logs, caches, intermediate certificates), the trained models (the value net and the move-order weights), and our 15 × 15 card file.  The 9 × 9 and 15 × 15 certificates are release assets of `snaky-15x15`.  The 13 × 13 and 14 × 14 partial certificates are available on request.

## What is not claimed

- The handicap statements and the 13 × 13 / 14 × 14 counts rest on the Python checker (or, for the 11 unchecked 13 × 13 classes, on the search alone), not on Lean.
- One project wrote both the search and the checker; the checker is independent of the search code but not of its authors.
- Our search for prior work on finite handicap boards was not exhaustive.
