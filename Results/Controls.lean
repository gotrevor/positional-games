import PositionalGames.Breaker.Check
import Results.Data8x9

/-!
# Negative controls for the Breaker checker

Each control corrupts one reachable node of the accepted 8 × 9 certificate.  The node IDs
are stable references in `certData`; offsets are recomputed from the encoded data so the
mutations do not duplicate the 1.4 MB certificate literal.
-/
namespace Snaky.Data8x9.Controls

open PositionalGames.Breaker

def reusedCellData : String :=
  let b := certData.toUTF8
  let off := (nodeOffsets b)[10860]!
  String.fromUTF8! (b.set! (off + 3) b[off + 5]!)

def droppedPairData : String :=
  let b := certData.toUTF8
  let off := (nodeOffsets b)[7236]!
  let b := (b.set! (off + 1) 33).set! (off + 2) 61
  String.fromUTF8! ((b.extract 0 (off + 3)).append (b.extract (off + 5) b.size))

def droppedBlackMoveData : String :=
  let b := certData.toUTF8
  let off := (nodeOffsets b)[10719]!
  let b := (b.set! (off + 1) 33).set! (off + 2) 100
  String.fromUTF8! ((b.extract 0 (off + 3)).append (b.extract (off + 9) b.size))

theorem rejects_reused_cell :
    checkCert certRows certCols certRoot certBlack certWhite reusedCellData = false := by
  native_decide

theorem rejects_dropped_pair :
    checkCert certRows certCols certRoot certBlack certWhite droppedPairData = false := by
  native_decide

theorem rejects_dropped_black_move :
    checkCert certRows certCols certRoot certBlack certWhite droppedBlackMoveData = false := by
  native_decide

end Snaky.Data8x9.Controls
