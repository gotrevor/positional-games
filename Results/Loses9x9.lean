import PositionalGames.Breaker.Sound
import Results.Statement
import Results.Data9x9

/-- **Snaky loses on 9 × 9.**  Certificate: release `9x9-certs` of `gotrevor/snaky-15x15`,
encoded by `scripts/gen-9x9.sh`.  `native_decide` takes about 20 minutes; the build peaks near 3.2 GB. -/
theorem Snaky.snaky_loses_9x9 : Snaky.LosesOn9x9 :=
  PositionalGames.Breaker.checkCert_sound (R := 9) (C := 9) (root := Snaky.Data9x9.certRoot)
    (data := Snaky.Data9x9.certData) (by native_decide)
