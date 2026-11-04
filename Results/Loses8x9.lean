import PositionalGames.Breaker.Sound
import Results.Statement
import Results.Data8x9

/-- Snaky loses on 8 × 9.  The fast test of the checker pipeline (about 5 s). -/
theorem Snaky.snaky_loses_8x9 : Snaky.LosesOn8x9 :=
  PositionalGames.Breaker.checkCert_sound (R := 8) (C := 9) (root := Snaky.Data8x9.certRoot)
    (data := Snaky.Data8x9.certData) (by native_decide)
