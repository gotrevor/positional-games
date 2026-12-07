import PositionalGames.Breaker.Bitmask
import PositionalGames.Breaker.Pairing

-- Lean 4.36 resolves `==` / list membership on `Nat` and `UInt8` through order-package
-- instances that depend on `Classical.choice`; keep the decidable-equality instances.
attribute [local instance high] instBEqOfDecidableEq instLawfulBEq

/-!
# Soundness of checked paving leaves

The compiled checker validates paving endpoints with a linear used-cell bitmask.  This
module exposes the facts hidden by that recursion and turns an accepted `P` payload into
the abstract `Pairing` consumed by `pairingStrategy`.
-/
namespace PositionalGames.Breaker

/-- Two distinct paving entries have no endpoint in common. -/
def PavingPairDisjoint (p q : Nat × Nat) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Propositional facts exposed by the linear pair validator. -/
structure ValidPavingPairs (free used : Nat) (pairs : List (Nat × Nat)) : Prop where
  ne : ∀ ⦃x y⦄, (x, y) ∈ pairs → x ≠ y
  free : ∀ ⦃x y⦄, (x, y) ∈ pairs → mem x free = true ∧ mem y free = true
  unused : ∀ ⦃x y⦄, (x, y) ∈ pairs → mem x used = false ∧ mem y used = false
  pairwise : pairs.Pairwise PavingPairDisjoint

theorem pavingPairsValidAux_sound {free used : Nat} {pairs : List (Nat × Nat)}
    (h : pavingPairsValidAux free used pairs = true) :
    ValidPavingPairs free used pairs := by
  induction pairs generalizing used with
  | nil =>
      constructor <;> simp
  | cons p pairs ih =>
      rcases p with ⟨x, y⟩
      simp only [pavingPairsValidAux, Bool.and_eq_true, bne_iff_ne] at h
      rcases h with ⟨⟨⟨⟨⟨hxy, hxf⟩, hyf⟩, hxu⟩, hyu⟩, htail⟩
      simp only [Bool.not_eq_true'] at hxu hyu
      let used' := used ||| bit x ||| bit y
      have hvalid : ValidPavingPairs free used' pairs := ih htail
      have cross : ∀ q ∈ pairs, PavingPairDisjoint (x, y) q := by
        rintro ⟨a, b⟩ hab
        have ha := (hvalid.unused hab).1
        have hb := (hvalid.unused hab).2
        simp only [used', mem_or, mem_bit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ha hb
        exact ⟨fun h => ha.1.2 h.symm, fun h => hb.1.2 h.symm,
          fun h => ha.2 h.symm, fun h => hb.2 h.symm⟩
      constructor
      · intro a b hab
        rcases List.mem_cons.1 hab with hab | hab
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          exact hxy
        · exact hvalid.ne hab
      · intro a b hab
        rcases List.mem_cons.1 hab with hab | hab
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          exact ⟨hxf, hyf⟩
        · exact hvalid.free hab
      · intro a b hab
        rcases List.mem_cons.1 hab with hab | hab
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          exact ⟨hxu, hyu⟩
        · have hu := hvalid.unused hab
          simp only [used', mem_or, Bool.or_eq_false_iff] at hu
          exact ⟨hu.1.1.1, hu.2.1.1⟩
      · exact List.pairwise_cons.2 ⟨cross, hvalid.pairwise⟩

/-- The symmetric mate relation represented by a list of unordered paving pairs. -/
def pavingMate (pairs : List (Nat × Nat)) (x y : Nat) : Prop :=
  (x, y) ∈ pairs ∨ (y, x) ∈ pairs

theorem pavingPairDisjoint_symm {p q : Nat × Nat}
    (h : PavingPairDisjoint p q) : PavingPairDisjoint q p := by
  exact ⟨fun hp => h.1 hp.symm, fun hp => h.2.2.1 hp.symm,
    fun hp => h.2.1 hp.symm, fun hp => h.2.2.2 hp.symm⟩

theorem pairwise_pavingPairDisjoint_eq_or_disjoint {pairs : List (Nat × Nat)}
    (h : pairs.Pairwise PavingPairDisjoint) {p q : Nat × Nat}
    (hp : p ∈ pairs) (hq : q ∈ pairs) : p = q ∨ PavingPairDisjoint p q := by
  induction pairs generalizing p q with
  | nil => simp at hp
  | cons a pairs ih =>
      rw [List.pairwise_cons] at h
      rcases List.mem_cons.1 hp with hp | hp
      · rcases List.mem_cons.1 hq with hq | hq
        · exact Or.inl (hp.trans hq.symm)
        · subst p
          exact Or.inr (h.1 q hq)
      · rcases List.mem_cons.1 hq with hq | hq
        · subst q
          exact Or.inr (pavingPairDisjoint_symm (h.1 p hp))
        · exact ih h.2 hp hq

theorem ValidPavingPairs.mate_ne {free used : Nat} {pairs : List (Nat × Nat)}
    (h : ValidPavingPairs free used pairs) {x y : Nat}
    (hxy : pavingMate pairs x y) : x ≠ y := by
  rcases hxy with hxy | hyx
  · exact h.ne hxy
  · exact fun hEq => h.ne hyx hEq.symm

theorem ValidPavingPairs.mate_symm {free used : Nat} {pairs : List (Nat × Nat)}
    (_h : ValidPavingPairs free used pairs) {x y : Nat}
    (hxy : pavingMate pairs x y) : pavingMate pairs y x := by
  exact hxy.symm

theorem ValidPavingPairs.mate_unique {free used : Nat} {pairs : List (Nat × Nat)}
    (h : ValidPavingPairs free used pairs) {x y z : Nat}
    (hxy : pavingMate pairs x y) (hxz : pavingMate pairs x z) : y = z := by
  rcases hxy with hxy | hyx <;> rcases hxz with hxz | hzx
  · rcases pairwise_pavingPairDisjoint_eq_or_disjoint h.pairwise hxy hxz with hEq | hd
    · exact congrArg Prod.snd hEq
    · exact False.elim (hd.1 rfl)
  · rcases pairwise_pavingPairDisjoint_eq_or_disjoint h.pairwise hxy hzx with hEq | hd
    · exact (congrArg Prod.snd hEq).trans (congrArg Prod.fst hEq)
    · exact False.elim (hd.2.1 rfl)
  · rcases pairwise_pavingPairDisjoint_eq_or_disjoint h.pairwise hyx hxz with hEq | hd
    · exact (congrArg Prod.fst hEq).trans (congrArg Prod.snd hEq)
    · exact False.elim (hd.2.2.1 rfl)
  · rcases pairwise_pavingPairDisjoint_eq_or_disjoint h.pairwise hyx hzx with hEq | hd
    · exact congrArg Prod.fst hEq
    · exact False.elim (hd.2.2.2 rfl)

theorem ValidPavingPairs.mate_free {free used : Nat} {pairs : List (Nat × Nat)}
    (h : ValidPavingPairs free used pairs) {x y : Nat}
    (hxy : pavingMate pairs x y) : mem x free = true ∧ mem y free = true := by
  rcases hxy with hxy | hyx
  · exact h.free hxy
  · exact (h.free hyx).symm

theorem checkPaving_valid {free : Nat} {live : Array Nat} {pairs : List (Nat × Nat)}
    (h : checkPaving free live pairs = true) : ValidPavingPairs free 0 pairs := by
  simp only [checkPaving, Bool.and_eq_true] at h
  exact pavingPairsValidAux_sound h.1

theorem checkPaving_covers {free : Nat} {live : Array Nat} {pairs : List (Nat × Nat)}
    (h : checkPaving free live pairs = true) {p : Nat} (hp : p ∈ live) :
    ∃ x y, pavingMate pairs x y ∧ (bit x ||| bit y) &&& p = bit x ||| bit y := by
  simp only [checkPaving, Bool.and_eq_true] at h
  have hall := h.2
  have hpall := (Array.all_eq_true_iff_forall_mem.mp hall) p hp
  rcases Array.any_eq_true.mp hpall with ⟨i, hi, hcovered⟩
  have hmem := Array.getElem_mem hi
  rw [Array.mem_map] at hmem
  rcases hmem with ⟨q, hq, hqmask⟩
  rw [← hqmask] at hcovered
  rw [List.mem_toArray] at hq
  rcases q with ⟨x, y⟩
  simp only [pavingPairMask, beq_iff_eq] at hcovered
  exact ⟨x, y, Or.inl hq, hcovered⟩

/-- The exact Boolean paving check used by `checkNode` produces the abstract pairing
invariant at the represented game position. -/
theorem checkPaving_pairing {P : List (List Nat)} {N : Nat} {B W : List Nat}
    {pairs : List (Nat × Nat)}
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    (hBW : ∀ x ∈ B, x ∉ W)
    (hcheck :
      checkPaving ((bit N - 1) ^^^ (mask B ||| mask W))
        ((P.map mask).toArray.filter fun p => p &&& mask W == 0) pairs = true) :
    Pairing P N B W (pavingMate pairs) := by
  let free := (bit N - 1) ^^^ (mask B ||| mask W)
  let live := (P.map mask).toArray.filter fun p => p &&& mask W == 0
  have hvalid : ValidPavingPairs free 0 pairs := checkPaving_valid hcheck
  constructor
  · intro x y hxy
    exact hvalid.mate_ne hxy
  · intro x y hxy
    exact hvalid.mate_symm hxy
  · intro x y z hxy hxz
    exact hvalid.mate_unique hxy hxz
  · intro x y hxy
    have hfree := hvalid.mate_free hxy
    have hx := (mem_free_eq_true_iff hB hW).1 hfree.1
    have hy := (mem_free_eq_true_iff hB hW).1 hfree.2
    exact ⟨hx.1, hy.1⟩
  · intro x y hxy
    have hfree := hvalid.mate_free hxy
    have hx := (mem_free_eq_true_iff hB hW).1 hfree.1
    have hy := (mem_free_eq_true_iff hB hW).1 hfree.2
    exact ⟨hx.2.1, hx.2.2, hy.2.1, hy.2.2⟩
  · intro x hx
    exact hBW x hx
  · intro p hp hlive
    have hpmapped : mask p ∈ (P.map mask).toArray := by
      rw [List.mem_toArray, List.mem_map]
      exact ⟨p, hp, rfl⟩
    have hpfilter : mask p ∈ live := by
      rw [Array.mem_filter]
      refine ⟨hpmapped, ?_⟩
      have hz : mask p &&& mask W = 0 := (mask_and_eq_zero_iff p W).2 hlive
      simp [hz]
    obtain ⟨x, y, hxy, hcovered⟩ := checkPaving_covers hcheck hpfilter
    have hmem := (pair_and_mask_eq_pair_iff x y p).1 hcovered
    exact ⟨x, y, hxy, hmem.1, hmem.2⟩

/-- Soundness of one accepted paving leaf, stated directly in game semantics. -/
theorem checkPaving_sound {P : List (List Nat)} {N : Nat} {B W : List Nat}
    {pairs : List (Nat × Nat)}
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    (hBW : ∀ x ∈ B, x ∉ W)
    (hcheck :
      checkPaving ((bit N - 1) ^^^ (mask B ||| mask W))
        ((P.map mask).toArray.filter fun p => p &&& mask W == 0) pairs = true) :
    ¬ Snaky.BlackWins P N B W :=
  pairingStrategy (checkPaving_pairing hB hW hBW hcheck)

end PositionalGames.Breaker
