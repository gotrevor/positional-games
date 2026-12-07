import PositionalGames.Game

/-!
# Snaky: handicap results and the open boards, as statements

Read these against `PositionalGames/Game.lean`.  `BlackWins P N B W`: Black (Maker) is to move
with stones `B`, White with stones `W`, and Black forces a placement.  Board `R × C` = `R` rows,
`C` columns; cell `i = r * C + c`, named like Halupczok and Schlage-Puchta (column letter, row
number, `a1` = cell 0).

None of these is proved in Lean.  The three handicap statements are backed by Maker certificates
in `data/` that the Python checker (`search/snaky/checker/check.py`) accepts; a Lean checker for
Maker certificates is not part of this repository yet.  The square-board statements are open.
See [docs/notes/snaky-search.md](../docs/notes/snaky-search.md).
-/
namespace Snaky

/-- **Handicap 1 wins on 13 × 12.**  One Black stone at `g7` (cell 78), no White stones, Black to
move: Black forces Snaky on the 13-row × 12-column board.  Halupczok and Schlage-Puchta
(*Achieving Snaky*, Integers 7, 2007, Theorem 1(2)) prove the handicap-1 win on the plane; this
is a finite board for it.

Evidence: `data/snaky-handicap1-13x12.json.gz` (737,320 nodes), `VALID black wins 13x12`. -/
def HandicapOneWins13x12 : Prop := BlackWins (placements 13 12 snaky) (13 * 12) [78] []

/-- **Handicap 2 (vertical domino) wins on 11 × 10.**  Black stones at cells 45 and 55, no White
stones, Black to move.

Evidence: `data/snaky-handicap2-domino-11x10.json.gz` (11,510 nodes), `VALID black wins 11x10`. -/
def HandicapTwoDominoWins11x10 : Prop := BlackWins (placements 11 10 snaky) (11 * 10) [45, 55] []

/-- **Handicap 2 (diagonal pair) wins on 13 × 11.**  Black stones at cells 59 and 71, no White
stones, Black to move.

Evidence: `data/snaky-handicap2-diagonal-13x11.json.gz` (21,868 nodes),
`VALID black wins 13x11`. -/
def HandicapTwoDiagonalWins13x11 : Prop :=
  BlackWins (placements 13 11 snaky) (13 * 11) [59, 71] []

/-- Black, moving first on the empty `n × n` board, forces Snaky.  True for `n = 15` (a Maker
certificate, kernel-checked in `gotrevor/snaky-15x15` as `snaky_wins_15x15`) and false for
`n ≤ 9` (`snaky_loses_9x9` here, with board monotonicity).  Snaky's board number, the least `n`
with `WinsOnSquare n`, is therefore one of 10, …, 15. -/
def WinsOnSquare (n : Nat) : Prop := BlackWins (placements n n snaky) (n * n) [] []

/-- **Open: does Breaker still win on 10 × 10?**  The smallest open square board. -/
def LosesOn10x10 : Prop := ¬ WinsOnSquare 10

/-- **Open: does Maker win on 13 × 13?**  Partial evidence: with Black first at the centre `g7`,
21 of the 22 symmetry classes of White replies inside the zone of the handicap-1 pass proof have
Maker certificates from the search (10 of them run through the checker so far); the reply `g6`,
touching the centre stone, is open.  See the note. -/
def WinsOn13x13 : Prop := WinsOnSquare 13

/-- **Open: does Maker already win on 14 × 14?**  The largest open square board.  Translating the
15 × 15 certificates covers about half of the root (the note has the counts); the replies that
touch Black's first stone are not covered. -/
def WinsOn14x14 : Prop := WinsOnSquare 14

end Snaky
