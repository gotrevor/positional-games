import PositionalGames.Breaker.Check

-- Lean 4.36 resolves `==` / list membership on `Nat` and `UInt8` through order-package
-- instances that depend on `Classical.choice`; keep the decidable-equality instances.
attribute [local instance high] instBEqOfDecidableEq instLawfulBEq

/-!
# Bitmask semantics for the Breaker checker

The compiled checker represents finite cell sets as natural-number bitmasks.  These lemmas
connect its Boolean operations to the list/set propositions used by the soundness proof.
-/
namespace PositionalGames.Breaker

theorem mem_eq_testBit (c m : Nat) : mem c m = m.testBit c := by
  unfold mem
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rfl

theorem mem_or (c x y : Nat) : mem c (x ||| y) = (mem c x || mem c y) := by
  simp [mem_eq_testBit]

theorem mem_and (c x y : Nat) : mem c (x &&& y) = (mem c x && mem c y) := by
  simp [mem_eq_testBit]

theorem mem_xor (c x y : Nat) : mem c (x ^^^ y) = (mem c x != mem c y) := by
  rw [mem_eq_testBit, Nat.testBit_xor, ← mem_eq_testBit, ← mem_eq_testBit]

theorem mem_bit (c d : Nat) : mem c (bit d) = decide (c = d) := by
  rw [mem_eq_testBit]
  simp [bit, Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

theorem mem_mask (c : Nat) (l : List Nat) : mem c (mask l) = decide (c ∈ l) := by
  suffices ∀ m, mem c (l.foldl (fun m d => m ||| bit d) m) =
      (mem c m || decide (c ∈ l)) by
    simpa [mask, mem_eq_testBit] using this 0
  induction l with
  | nil => simp
  | cons d l ih =>
      intro m
      simp only [List.foldl_cons, List.mem_cons, ih, mem_or, mem_bit]
      by_cases hcd : c = d <;> simp [hcd]

theorem mem_mask_eq_true_iff (c : Nat) (l : List Nat) :
    mem c (mask l) = true ↔ c ∈ l := by
  simp [mem_mask]

theorem mask_cons (c : Nat) (l : List Nat) :
    mask (c :: l) = mask l ||| bit c := by
  apply Nat.eq_of_testBit_eq
  intro z
  rw [← mem_eq_testBit z (mask (c :: l)), ← mem_eq_testBit z (mask l ||| bit c)]
  simp [mem_mask, mem_or, mem_bit, eq_comm, Bool.or_comm]

theorem mem_moveMask_fold (z : Nat) (entries : List MoveEntry) (out : Nat) :
    mem z (entries.foldl (fun moves e => moves ||| bit e.black) out) =
      (mem z out || entries.any fun e => decide (e.black = z)) := by
  induction entries generalizing out with
  | nil => simp
  | cons e entries ih =>
      simp only [List.foldl_cons, ih, List.any_cons, mem_or, mem_bit]
      simp [eq_comm, Bool.or_assoc]

/-- A bit is set in an `M` node's explicit-move mask exactly when some decoded entry has
that Black move. -/
theorem mem_moveMask_eq_true_iff (z : Nat) (entries : List MoveEntry) :
    mem z (moveMask entries) = true ↔ ∃ e, e ∈ entries ∧ e.black = z := by
  rw [moveMask, mem_moveMask_fold]
  simp [mem_eq_testBit]

theorem mem_list_foldl_or (z : Nat) (l : List Nat) (out : Nat) :
    mem z (l.foldl (fun x y => x ||| y) out) =
      (mem z out || l.any fun x => mem z x) := by
  induction l generalizing out with
  | nil => simp
  | cons x l ih =>
      simp only [List.foldl_cons, ih, List.any_cons, mem_or]
      simp [Bool.or_assoc]

/-- Membership in the union mask accumulated from an array. -/
theorem mem_array_foldl_or_eq_true_iff (z : Nat) (a : Array Nat) :
    mem z (a.foldl (fun x y => x ||| y) 0) = true ↔
      ∃ x, x ∈ a ∧ mem z x = true := by
  rw [← Array.foldl_toList, mem_list_foldl_or]
  have hz0 : mem z 0 = false := by simp [mem_eq_testBit]
  rw [hz0, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨x, hxa, hx⟩
    exact ⟨x, by simpa using hxa, hx⟩
  · rintro ⟨x, hxa, hx⟩
    exact ⟨x, by simpa using hxa, hx⟩

theorem mem_permute_fold (z : Nat) (g : Array Nat) (m : Nat) (l : List Nat) (out : Nat) :
    mem z (l.foldl
      (fun out c => if mem c m then out ||| bit g[c]! else out) out) =
      (mem z out || l.any fun c => mem c m && decide (g[c]! = z)) := by
  induction l generalizing out with
  | nil => simp
  | cons c l ih =>
      simp only [List.foldl_cons, ih, List.any_cons]
      cases hcm : mem c m <;>
        simp [mem_or, mem_bit, Bool.or_assoc, eq_comm]

/-- A bit is set in a permuted mask exactly when it is the image of a set input cell. -/
theorem mem_permute_eq_true_iff (z : Nat) (g : Array Nat) (N m : Nat) :
    mem z (permute g N m) = true ↔
      ∃ c, c < N ∧ mem c m = true ∧ g[c]! = z := by
  rw [permute, mem_permute_fold]
  simp [mem_eq_testBit]

theorem mem_full (c N : Nat) : mem c (bit N - 1) = decide (c < N) := by
  rw [mem_eq_testBit]
  simp [bit, Nat.shiftLeft_eq]

theorem mem_occupied_eq_true_iff (c : Nat) (B W : List Nat) :
    mem c (mask B ||| mask W) = true ↔ c ∈ B ∨ c ∈ W := by
  simp [mem_or, mem_mask]

/-- The checker's `full ^^^ occupied` mask is exactly the in-bounds unoccupied cells,
provided the position itself contains only in-bounds cells. -/
theorem mem_free_eq_true_iff {c N : Nat} {B W : List Nat}
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N) :
    mem c ((bit N - 1) ^^^ (mask B ||| mask W)) = true ↔
      c < N ∧ c ∉ B ∧ c ∉ W := by
  simp only [mem_xor, mem_full, mem_or, mem_mask]
  by_cases hcN : c < N
  · simp [hcN]
  · have hcB : c ∉ B := fun hc => hcN (hB c hc)
    have hcW : c ∉ W := fun hc => hcN (hW c hc)
    simp [hcN, hcB, hcW]

/-- A placement mask is disjoint from the White mask exactly when the placement is live. -/
theorem mask_and_eq_zero_iff (p W : List Nat) :
    mask p &&& mask W = 0 ↔ ∀ {w}, w ∈ W → w ∉ p := by
  constructor
  · intro hzero w hwW hwp
    have hp : mem w (mask p) = true := (mem_mask_eq_true_iff w p).2 hwp
    have hw : mem w (mask W) = true := (mem_mask_eq_true_iff w W).2 hwW
    have hand : mem w (mask p &&& mask W) = true := by simp [mem_and, hp, hw]
    rw [hzero] at hand
    simp [mem_eq_testBit] at hand
  · intro hlive
    apply Nat.eq_of_testBit_eq
    intro c
    rw [← mem_eq_testBit c (mask p &&& mask W), ← mem_eq_testBit c 0]
    rw [mem_and, mem_mask, mem_mask]
    simp only [mem_eq_testBit]
    by_cases hcp : c ∈ p <;> by_cases hcW : c ∈ W
    · exact False.elim (hlive hcW hcp)
    · simp [hcp, hcW, Nat.testBit]
    · simp [hcp, hcW, Nat.testBit]
    · simp [hcp, hcW, Nat.testBit]

/-- The bitwise subset test used by the node guard says that every placement cell is
already Black. -/
theorem mask_and_eq_mask_iff (p B : List Nat) :
    mask p &&& mask B = mask p ↔ ∀ {x}, x ∈ p → x ∈ B := by
  constructor
  · intro h x hxp
    have hpmask : mem x (mask p) = true := (mem_mask_eq_true_iff x p).2 hxp
    have hx := congrArg (mem x) h
    rw [mem_and, hpmask, Bool.true_and] at hx
    exact (mem_mask_eq_true_iff x B).1 hx
  · intro h
    apply Nat.eq_of_testBit_eq
    intro c
    rw [← mem_eq_testBit c (mask p &&& mask B), ← mem_eq_testBit c (mask p)]
    simp only [mem_and, mem_mask]
    by_cases hcp : c ∈ p
    · simp [hcp, h hcp]
    · simp [hcp]

/-- The bitwise subset test used by a paving node says that both endpoints lie in the
placement. -/
theorem pair_and_mask_eq_pair_iff (x y : Nat) (p : List Nat) :
    (bit x ||| bit y) &&& mask p = bit x ||| bit y ↔ x ∈ p ∧ y ∈ p := by
  constructor
  · intro h
    constructor
    · have hxpair : mem x (bit x ||| bit y) = true := by simp [mem_or, mem_bit]
      have hx := congrArg (mem x) h
      rw [mem_and, hxpair, Bool.true_and] at hx
      exact (mem_mask_eq_true_iff x p).1 hx
    · have hypair : mem y (bit x ||| bit y) = true := by simp [mem_or, mem_bit]
      have hy := congrArg (mem y) h
      rw [mem_and, hypair, Bool.true_and] at hy
      exact (mem_mask_eq_true_iff y p).1 hy
  · rintro ⟨hxp, hyp⟩
    apply Nat.eq_of_testBit_eq
    intro c
    rw [← mem_eq_testBit c ((bit x ||| bit y) &&& mask p),
      ← mem_eq_testBit c (bit x ||| bit y)]
    simp only [mem_and, mem_or, mem_bit, mem_mask]
    by_cases hcx : c = x
    · subst c
      simp [hxp]
    · by_cases hcy : c = y
      · subst c
        simp [hyp]
      · simp [hcx, hcy]

end PositionalGames.Breaker
