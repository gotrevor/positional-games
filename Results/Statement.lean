import PositionalGames.Game

/-!
# The Snaky Breaker results, as statements

Read these against `PositionalGames/Game.lean` (verbatim from `snaky-15x15`).  Board
`R × C` = `R` rows, `C` columns; Black (Maker) moves first on the empty board.
-/
namespace Snaky

/-- Snaky loses on 9 × 9: Black cannot force a placement.  Settles the 9 × 9 challenge of
Diptarama, Yoshinaka and Shinohara (2016) and Mayer-Eichberger and Saffidine (2020). -/
def LosesOn9x9 : Prop := ¬ BlackWins (placements 9 9 snaky) (9 * 9) [] []

/-- 8 rows × 9 columns: implied by 9 × 9 via board monotonicity, kept as the fast test case. -/
def LosesOn8x9 : Prop := ¬ BlackWins (placements 8 9 snaky) (8 * 9) [] []

end Snaky
