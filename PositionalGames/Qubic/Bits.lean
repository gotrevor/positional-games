import PositionalGames.Qubic.Game

/-!
# Bitboards

A set of cells as a `UInt64` (bit `c` = cell `c`).  `has b c` is membership; the lemmas reduce the
bit operations the checker uses to Boolean operations on membership.
-/
namespace PositionalGames.Qubic

abbrev BB := UInt64

/-- The bitboard of the single cell `c`. -/
@[inline] def bit (c : Cell) : BB := (1 : UInt64) <<< c.val.toUInt64

/-- Membership. -/
@[inline] def has (b : BB) (c : Cell) : Bool := (b &&& bit c) != 0

/-- The position with X on `x` and O on `o`. -/
def toPos (x o : BB) : Pos := ⟨has x, has o⟩

theorem toBitVec_bit (c : Cell) : (bit c).toBitVec = BitVec.twoPow 64 c.val := by
  have hc := c.isLt
  simp only [bit, UInt64.toBitVec_shiftLeft]
  rw [BitVec.shiftLeft_eq', BitVec.twoPow_eq]
  congr 1
  simp only [Nat.toUInt64, UInt64.toBitVec_ofNat']
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt (show c.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt hc]

theorem twoPow_ne_zero {c : Nat} (hc : c < 64) : BitVec.twoPow 64 c ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_twoPow_of_lt hc] at this
  simp at this

theorem has_iff (b : BB) (c : Cell) : has b c = b.toBitVec.getLsbD c.val := by
  have hc := c.isLt
  have key : (b &&& bit c).toBitVec =
      if b.toBitVec.getLsbD c.val then BitVec.twoPow 64 c.val else 0#64 := by
    rw [UInt64.toBitVec_and, toBitVec_bit, BitVec.and_twoPow]
  unfold has
  cases h : b.toBitVec.getLsbD c.val
  · rw [h] at key
    have : (b &&& bit c) = 0 := UInt64.toBitVec_inj.1 (by rw [key]; rfl)
    simp [this]
  · rw [h] at key
    have : (b &&& bit c) ≠ 0 := by
      intro e
      rw [e] at key
      exact twoPow_ne_zero hc key.symm
    simp [this]

@[simp] theorem has_and (a b : BB) (c : Cell) : has (a &&& b) c = (has a c && has b c) := by
  simp [has_iff]

@[simp] theorem has_or (a b : BB) (c : Cell) : has (a ||| b) c = (has a c || has b c) := by
  simp [has_iff]

@[simp] theorem has_not (a : BB) (c : Cell) : has (~~~a) c = !has a c := by
  simp [has_iff, c.isLt]

@[simp] theorem has_bit (d c : Cell) : has (bit d) c = decide (c = d) := by
  rw [has_iff, toBitVec_bit, BitVec.getLsbD_twoPow]
  simp only [d.isLt, decide_true, Bool.true_and]
  by_cases h : c = d
  · subst h; simp
  · have : d.val ≠ c.val := fun e => h (Fin.ext e.symm)
    simp [h, this]

@[simp] theorem has_zero (c : Cell) : has 0 c = false := by
  simp [has_iff]

/-- Bitboards with the same members are equal. -/
theorem bb_ext {a b : BB} (h : ∀ c, has a c = has b c) : a = b := by
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := h ⟨i, hi⟩
  simpa [has_iff] using this

theorem exists_has_of_ne {b : BB} (h : b ≠ 0) : ∃ c, has b c = true := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply bb_ext
  intro c
  simp only [has_zero]
  cases hb : has b c
  · rfl
  · exact absurd ⟨c, hb⟩ hn

theorem has_add (b : BB) (m : Cell) : has (b ||| bit m) = add (has b) m := by
  funext c
  simp [add, Bool.or_comm]

theorem toPos_playX (x o : BB) (m : Cell) : toPos (x ||| bit m) o = (toPos x o).playX m := by
  simp [toPos, Pos.playX, has_add]

theorem toPos_playO (x o : BB) (c : Cell) : toPos x (o ||| bit c) = (toPos x o).playO c := by
  simp [toPos, Pos.playO, has_add]

/-! ## Cell lists as masks -/

def maskOf (L : List Cell) : BB := L.foldr (fun c acc => bit c ||| acc) 0

@[simp] theorem has_maskOf (L : List Cell) (c : Cell) : has (maskOf L) c = decide (c ∈ L) := by
  induction L with
  | nil => simp [maskOf]
  | cons d L ih =>
    simp only [maskOf, List.foldr_cons] at ih ⊢
    simp [ih, List.mem_cons]

/-- `has (foldl (· ||| f ·) acc l)`: the union. -/
theorem has_foldl_or {α : Type} (f : α → BB) (l : List α) (acc : BB) (c : Cell) :
    has (l.foldl (fun a x => a ||| f x) acc) c = true ↔ has acc c = true ∨ ∃ x ∈ l, has (f x) c = true := by
  induction l generalizing acc with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, ih, has_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨x, hx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, Or.inl rfl, h⟩
      · exact Or.inr ⟨x, Or.inr hx, h⟩
    · rintro (h | ⟨x, rfl | hx, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨x, hx, h⟩

/-- All 64 cells. -/
def allCells : List Cell := List.finRange 64

theorem mem_allCells (c : Cell) : c ∈ allCells := List.mem_finRange c

end PositionalGames.Qubic
