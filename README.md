# positional-games

Lean 4 proofs about Maker-Breaker positional games.  First result: **Snaky loses on 9 × 9.**

[ Written by Claude (Anthropic) at Trevor Morris's direction; the proofs are machine-produced and the Lean statements are the evidence. ]

## The result

```lean
theorem Snaky.snaky_loses_9x9 : Snaky.LosesOn9x9
-- LosesOn9x9 := ¬ BlackWins (placements 9 9 snaky) (9 * 9) [] []
```

In the achievement game for Harary's Snaky hexomino on the empty 9 × 9 board, with Black (Maker) moving first, Black cannot force a copy of Snaky.  The game is defined in [`PositionalGames/Game.lean`](PositionalGames/Game.lean), copied unchanged from [`gotrevor/snaky-15x15`](https://github.com/gotrevor/snaky-15x15) so that this statement and `snaky_wins_15x15` share their definitions.  The statements live in [`Results/Statement.lean`](Results/Statement.lean).  The mathematical write-up is [snaky-9x9.md](https://github.com/gotrevor/snaky-15x15/blob/main/docs/notes/snaky-9x9.md).

## How it is proved

- [`PositionalGames/Breaker/Check.lean`](PositionalGames/Breaker/Check.lean) is a Boolean checker for Breaker certificates: a tree of White replies whose leaves are pavings (disjoint pairs of empty cells that meet every live placement).
- [`PositionalGames/Breaker/Sound.lean`](PositionalGames/Breaker/Sound.lean) proves `checkCert_sound`: if the checker accepts, Black does not win.  Its axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [`Results/Loses9x9.lean`](Results/Loses9x9.lean) runs the checker on the published 3.65 M-node certificate with `native_decide`.

**Trust.**  The soundness theorem is kernel-checked.  The certificate run is not: `native_decide` evaluates the compiled checker, and `#print axioms Snaky.snaky_loses_9x9` lists one extra axiom for that evaluation.  So the result trusts the Lean compiler in addition to the kernel.

## Build

```sh
lake build                                  # library, 8 × 9 instance (a few seconds), checker controls
scripts/gen-9x9.sh && lake build Results9x9 # 9 × 9: fetch + hash-check the certificate, then about 20 minutes, ~3.2 GB
```

`Snaky.snaky_loses_8x9` is the same pipeline on an 8 × 9 board, and [`Results/Controls.lean`](Results/Controls.lean) proves that the checker rejects three corrupted certificates.

## License

Apache 2.0.
