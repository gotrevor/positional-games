# Direction: prove the Breaker checker sound 🐍

**Status (2026-11-04): done.**  `checkCert_sound` is proved; this is the design record.

**Goal.**  Make `PositionalGames/Breaker/Sound.lean` sorry-free:

```lean
theorem checkCert_sound {R C root : Nat} {data : String}
    (h : checkCert R C root [] [] data = true) :
    ¬ Snaky.BlackWins (Snaky.placements R C Snaky.snaky) (R * C) [] []
```

With it, `Results/Loses8x9.lean` (`snaky_loses_8x9`, ~5 s) and `Results/Loses9x9.lean`
(`snaky_loses_9x9`, ~20 min, ~3.2 GB) are complete proofs, trusting `native_decide` for the
checker run (Trevor's call, 2026-11-03: the checker is plain code, the risk is low).

## Fixed: do not change

- `PositionalGames/Game.lean` - verbatim from `gotrevor/snaky-15x15` `b18ed32` (only the
  provenance comment was added).  The results must be stated against these definitions.
- `Results/Statement.lean` (`LosesOn9x9`, `LosesOn8x9`) and the theorem statements in
  `Results/Loses8x9.lean` and `Results/Loses9x9.lean`.
- The statement of `checkCert_sound`.  Strengthening it (arbitrary start positions) is fine if
  the empty-start corollary keeps this exact name and type.

## Free to change

- `PositionalGames/Breaker/Check.lean` may be rewritten into a proof-friendly form
  (`List.all`/`List.any`/structural recursion instead of `Id.run` loops with early return,
  lists instead of bitmasks, ...).  Constraints:
  - `lake build Results.Loses8x9` stays green and **stays under ~15 s** (today 4.1 s).  9 × 9 is
    ~280× the 8 × 9 work, so 15 s on 8 × 9 is ~70 min on 9 × 9: the ceiling.
  - Keep the input format of `scripts/encode.py`, or change both together.
  - Keep (or add) **teeth**: certificates the checker must reject.  `scripts/teeth.py` is not
    ported yet; add `Results/Controls.lean` with `checkCert ... = false := by native_decide` on
    corrupted 8 × 9 data (a reused cell, a dropped pair, a dropped Black move).
- New files under `PositionalGames/Breaker/` for lemmas.

## Proof plan (a suggestion, not a contract)

The checker walks a tree of positions `(B, W)`, Black to move.  At a `P` node it checks a
paving; at an `M` node it checks that every *relevant* Black move has an entry `(b, w, child)`
or is covered by a symmetry fixing the full Black and White cell sets, then recurses on
`(b::B, w::W)`.  Fuel makes it total; `true` implies every branch closed.

**2026-11-04 review correction.**  The Python checker used the weaker normalized-position
guard `(B ∩ U, U)`.  A complete replay showed that this extra strength is unnecessary: the
committed 8 × 9 certificate and all 16 files of the published 9 × 9 certificate still pass
when a covering symmetry must fix `B` and `W` themselves (8,484,151 reachable 9 × 9
node-positions and 6,057 symmetry-omitted relevant moves checked).  `Check.lean` now enforces
that stricter rule.  This retires the difficult "equal normalization implies equal outcome"
subroute from R3 without changing either result certificate.

1. **Bitmask bridge.**  `mem c (mask l) ↔ c ∈ l`, `mem` of `|||`, `&&&`, `^^^`; or drop the
   bitmasks for lists if that is cheaper (watch the 8 × 9 time).
2. **Semantics.**  Write `P := placements R C snaky`, `N := R * C`.  "Live" = no White stone.
   Positions reached satisfy: `B`, `W` disjoint, duplicate-free, cells `< N`, Black owns no
   placement.
3. **R4 paving (pairing strategy).**  If disjoint pairs of free cells meet every live placement
   in a pair, then `¬ BlackWins P N B W`.  Induction on `BlackWins`: Black plays `b`; White
   answers `b`'s partner if `b` is paired, otherwise any free cell (and if no cell is free,
   `WhiteToMoveLoses` has no `reply` case).  The pairing minus `b`'s pair still works.
4. **R1 monotone-white.**  `¬ BlackWins P N B W → w free → ¬ BlackWins P N B (w::W)` - or the
   form the induction needs.  The usual proof: Black's strategy in the bigger-`W` game is a
   strategy in the smaller one; mind the case where White's later move is `w` itself.
5. **R2 irrelevant cell.**  A Black stone on a cell in no live placement never matters
   (liveness depends only on `W`, and only shrinks).  White answers such a move by any free
   cell, using R1.
6. **R3 symmetry.**  A board symmetry `g` maps placements to placements.  If `g` fixes the
   full Black and White cell sets, then Black's move `c` and `g c` have the same outcome.
   `PositionalGames/Breaker/Symmetry.lean` proves the abstract transport of both mutual game
   trees and the checker-facing first-move form.  What remains is the Boolean bridge from
   `symmetries`/`permute` to that abstract `GameSymmetry`.  Prefer making the checker validate
   the forward/inverse arrays and their action on placement masks once at startup; then the
   soundness proof need not normalize the geometry of `Snaky.placements` by hand.
7. **Main induction** on the fuel, with the invariant "the checker accepted node `i` at
   `(B, W)`" implying `¬ BlackWins P N B W`.

Prior art in the same style: `lean/Snaky/CardsSound.lean` in `gotrevor/snaky-15x15` (public; https://github.com/gotrevor/snaky-15x15/blob/main/lean/Snaky/CardsSound.lean) proves the
Maker-side checker sound (induction on card height).  Read it for the `BlackWins` API.

