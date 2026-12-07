# snaky: search and checker

The program that found the Snaky certificates (Harary's Snaky hexomino, Maker-Breaker game on
rectangular boards).  The write-up, the handicap results and the open boards are in
[docs/notes/snaky-search.md](../../docs/notes/snaky-search.md).

| Piece | Where |
|---|---|
| Breaker (White) prover: reply tree + SAT pavings, piling, transpositions, proof-number search | `src/white.py`, `src/pns.py` |
| Maker (Black) prover: relevance zones via pass proofs, λ-search, split search | `src/black.py`, `src/lam.py`, `core/` (Rust) |
| Card lookup, OpenAI move hints, learned move order | `src/cards.py`, `src/oai.py`, `src/wfeat.py`, `src/value.py` |
| Checker (no code shared with the search; same file as in `gotrevor/snaky-15x15`) | `checker/check.py` |
| A root certificate citing one file per first move | `tools/white_top.py` |
| Known-answer controls, brute-force consistency, checker teeth | `tests/` |

```
./snaky white 8 8 --out snaky-8x8.json     # Breaker wins 8 x 8 (about 30 s)
./snaky check snaky-8x8.json               # the independent checker
./snaky black 7 7 --shape L5 --moves 7     # Maker wins the L-pentomino on 7 x 7
./snaky white 9 9 --first a1 --depth 5     # one Black first move on 9 x 9
./snaky test                               # the test suite (pytest)
```

Python with `uv` inline-dependency shebangs (`python-sat` / CaDiCaL; `torch` only for
`src/value.py`).  The Rust core builds with `cargo` on first use.  Cells are named like
Halupczok and Schlage-Puchta: column letter + row number, `a1` = bottom-left.
