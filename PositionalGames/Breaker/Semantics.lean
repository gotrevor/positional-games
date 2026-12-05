import PositionalGames.Game

-- Lean 4.36 resolves `==` / list membership on `Nat` and `UInt8` through order-package
-- instances that depend on `Classical.choice`; keep the decidable-equality instances.
attribute [local instance high] instBEqOfDecidableEq instLawfulBEq

/-!
# Structural facts about the Maker--Breaker game semantics

The checker's move-node rules compare positions after adding White stones and after
discarding cells which no longer occur in a live placement.  This module collects the
game-semantic lemmas needed for those comparisons, independently of the certificate format.
-/
namespace PositionalGames.Breaker

/-- A Black winning strategy from a legal position leaves at least one placement unblocked
by White.  This rules out the degenerate empty residual hypergraph in later normalization
arguments. -/
theorem blackWins_has_live_placement {P : List (List Nat)} {N : Nat} {B W : List Nat}
    (hwin : Snaky.BlackWins P N B W) (hBW : ∀ ⦃x⦄, x ∈ B → x ∉ W) :
    ∃ p, p ∈ P ∧ ∀ ⦃w⦄, w ∈ W → w ∉ p := by
  exact Snaky.BlackWins.rec
    (motive_1 := fun B W _ =>
      (∀ ⦃x⦄, x ∈ B → x ∉ W) → ∃ p, p ∈ P ∧ ∀ ⦃w⦄, w ∈ W → w ∉ p)
    (motive_2 := fun B W _ =>
      (∀ ⦃x⦄, x ∈ B → x ∉ W) → ∃ p, p ∈ P ∧ ∀ ⦃w⦄, w ∈ W → w ∉ p)
    (fun B W b _hbN _hbB hbW _h ih hBW =>
      ih (by
        intro x hxB
        rcases List.mem_cons.1 hxB with rfl | hxB
        · exact hbW
        · exact hBW hxB))
    (fun B W p hp howns hBW => by
      refine ⟨p, hp, ?_⟩
      intro w hwW hwp
      exact hBW (howns w hwp) hwW)
    (fun B W hfree _h ih hBW => by
      obtain ⟨w, hwN, hwB, hwW⟩ := hfree
      obtain ⟨p, hp, hlive⟩ := ih w hwN hwB hwW (by
        intro x hxB hxW
        rcases List.mem_cons.1 hxW with hEq | hxW
        · exact hwB (hEq ▸ hxB)
        · exact hBW hxB hxW)
      exact ⟨p, hp, fun _ hzW => hlive (List.mem_cons_of_mem w hzW)⟩)
    hwin hBW

/-- If Black has not already completed a placement, every winning position has a legal
Black move in the union of the live placements.  This is the semantic justification for
the checker's `rel := U &&& free` move domain; the remaining normalization theorem must
show that a winning strategy can choose such a move first. -/
theorem blackWins_has_relevant_move {P : List (List Nat)} {N : Nat} {B W : List Nat}
    (hwin : Snaky.BlackWins P N B W)
    (hBW : ∀ ⦃x⦄, x ∈ B → x ∉ W)
    (hbounded : ∀ ⦃p⦄, p ∈ P → ∀ ⦃x⦄, x ∈ p → x < N)
    (hnotWon : ∀ ⦃p⦄, p ∈ P → ¬ ∀ ⦃x⦄, x ∈ p → x ∈ B) :
    ∃ x, x < N ∧ x ∉ B ∧ x ∉ W ∧ ∃ p, p ∈ P ∧ x ∈ p ∧ ∀ ⦃w⦄, w ∈ W → w ∉ p := by
  obtain ⟨p, hp, hlive⟩ := blackWins_has_live_placement hwin hBW
  have hfree : ∃ x, x ∈ p ∧ x ∉ B := by
    apply Classical.byContradiction
    intro h
    apply hnotWon hp
    intro x hxp
    apply Classical.byContradiction
    intro hxB
    exact h ⟨x, hxp, hxB⟩
  obtain ⟨x, hxp, hxB⟩ := hfree
  exact ⟨x, hbounded hp hxp, hxB, fun hxW => hlive hxW hxp, p, hp, hxp, hlive⟩

/-- Removing White stones cannot destroy a Black winning strategy.

The proof is mutual over `BlackWins` and `WhiteToMoveLoses`.  The only subtle case is a
White reply which belongs to the larger White set and therefore was not legal in the
original strategy.  Choose any originally legal reply `v`; the recursive strategy after
`v` also works after the newly played reply because its White set is still a subset of
`v :: W`.
-/
theorem blackWins_of_white_subset {P : List (List Nat)} {N : Nat} {B W W' : List Nat}
    (hwin : Snaky.BlackWins P N B W) (hsub : ∀ ⦃x⦄, x ∈ W' → x ∈ W) :
    Snaky.BlackWins P N B W' := by
  exact Snaky.BlackWins.rec
    (motive_1 := fun B W _ =>
      ∀ W', (∀ ⦃x⦄, x ∈ W' → x ∈ W) → Snaky.BlackWins P N B W')
    (motive_2 := fun B W _ =>
      ∀ W', (∀ ⦃x⦄, x ∈ W' → x ∈ W) → Snaky.WhiteToMoveLoses P N B W')
    (fun B W b hbN hbB hbW _h ih W' hsub =>
      Snaky.BlackWins.move B W' b hbN hbB (fun hbW' => hbW (hsub hbW')) (ih W' hsub))
    (fun B _W p hp howns W' _hsub =>
      Snaky.WhiteToMoveLoses.won B W' p hp howns)
    (fun B W hfree _h ih W' hsub => by
      refine Snaky.WhiteToMoveLoses.reply B W' ?_ ?_
      · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
        exact ⟨v, hvN, hvB, fun hvW' => hvW (hsub hvW')⟩
      · intro w hwN hwB hwW'
        by_cases hwW : w ∈ W
        · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
          apply ih v hvN hvB hvW (w :: W')
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hxW'
          · exact List.mem_cons_of_mem v hwW
          · exact List.mem_cons_of_mem v (hsub hxW')
        · apply ih w hwN hwB hwW (w :: W')
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hxW'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem w (hsub hxW'))
    hwin W' hsub

/-- Single-stone form of `blackWins_of_white_subset`, matching checker rule R1. -/
theorem blackWins_remove_white {P : List (List Nat)} {N w : Nat} {B W : List Nat}
    (hwin : Snaky.BlackWins P N B (w :: W)) : Snaky.BlackWins P N B W :=
  blackWins_of_white_subset hwin (fun _ hx => List.mem_cons_of_mem w hx)

/-- Contrapositive form used by the soundness induction: an extra White stone preserves a
Breaker win. -/
theorem not_blackWins_add_white {P : List (List Nat)} {N w : Nat} {B W : List Nat}
    (hlose : ¬ Snaky.BlackWins P N B W) : ¬ Snaky.BlackWins P N B (w :: W) :=
  fun hwin => hlose (blackWins_remove_white hwin)

/-- White monotonicity at the intermediate, White-to-move position.  This companion to
`blackWins_of_white_subset` is useful when a strategy transformation changes stones before
White has replied. -/
theorem whiteToMoveLoses_of_white_subset {P : List (List Nat)} {N : Nat}
    {B W W' : List Nat} (hlose : Snaky.WhiteToMoveLoses P N B W)
    (hsub : ∀ ⦃x⦄, x ∈ W' → x ∈ W) : Snaky.WhiteToMoveLoses P N B W' := by
  cases hlose with
  | won B _W p hp howns =>
      exact Snaky.WhiteToMoveLoses.won B W' p hp howns
  | reply B W hfree h =>
      refine Snaky.WhiteToMoveLoses.reply B W' ?_ ?_
      · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
        exact ⟨v, hvN, hvB, fun hvW' => hvW (hsub hvW')⟩
      · intro w hwN hwB hwW'
        by_cases hwW : w ∈ W
        · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
          apply blackWins_of_white_subset (h v hvN hvB hvW)
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hxW'
          · exact List.mem_cons_of_mem v hwW
          · exact List.mem_cons_of_mem v (hsub hxW')
        · apply blackWins_of_white_subset (h w hwN hwB hwW)
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hxW'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem w (hsub hxW')

/-- A cell is irrelevant at a position when it occurs in no placement still live against
White's stones. -/
def CellIrrelevant (P : List (List Nat)) (W : List Nat) (z : Nat) : Prop :=
  ∀ ⦃p⦄, p ∈ P → (∀ ⦃w⦄, w ∈ W → w ∉ p) → z ∉ p

/-- Irrelevance is preserved when White acquires another stone, because the set of live
placements can only shrink. -/
theorem CellIrrelevant.cons {P : List (List Nat)} {W : List Nat} {z w : Nat}
    (h : CellIrrelevant P W z) : CellIrrelevant P (w :: W) z := by
  intro p hp hlive
  exact h hp (fun _ hxW => hlive (List.mem_cons_of_mem w hxW))

/-- Move an irrelevant occupied cell from Black to White without destroying a Black win.

This is the strategy-stealing core of checker rule R2.  In the `reply` case White may now
play a move that was previously occupied by Black.  Such a reply is impossible here because
the transferred cell is already White; all other replies are translated recursively, and
`blackWins_of_white_subset` merely reorders the two leading White stones.
-/
theorem blackWins_transfer_irrelevant {P : List (List Nat)} {N z : Nat}
    {B W : List Nat} (hwin : Snaky.BlackWins P N B W)
    (hzB : z ∈ B) (hzW : z ∉ W) (hirr : CellIrrelevant P W z)
    (hBW : ∀ ⦃x⦄, x ∈ B → x ∉ W) :
    Snaky.BlackWins P N (B.erase z) (z :: W) := by
  exact Snaky.BlackWins.rec
    (motive_1 := fun B W _ =>
      z ∈ B → z ∉ W → CellIrrelevant P W z →
        (∀ ⦃x⦄, x ∈ B → x ∉ W) → Snaky.BlackWins P N (B.erase z) (z :: W))
    (motive_2 := fun B W _ =>
      z ∈ B → z ∉ W → CellIrrelevant P W z →
        (∀ ⦃x⦄, x ∈ B → x ∉ W) →
          Snaky.WhiteToMoveLoses P N (B.erase z) (z :: W))
    (fun B W b hbN hbB hbW _h ih hzB hzW hirr hBW => by
      have hbz : b ≠ z := fun h => hbB (h ▸ hzB)
      refine Snaky.BlackWins.move (B.erase z) (z :: W) b hbN ?_ ?_ ?_
      · exact fun hb => hbB (List.mem_of_mem_erase hb)
      · intro hb
        rcases List.mem_cons.1 hb with hbz' | hbW'
        · exact hbz hbz'
        · exact hbW hbW'
      · have htrans := ih (List.mem_cons_of_mem b hzB) hzW hirr (by
          intro x hxB
          rcases List.mem_cons.1 hxB with rfl | hxB
          · exact hbW
          · exact hBW hxB)
        simpa [List.erase_cons, hbz] using htrans)
    (fun B W p hp howns hzB hzW hirr hBW => by
      have hlive : ∀ ⦃w⦄, w ∈ W → w ∉ p := by
        intro w hwW hwp
        exact hBW (howns w hwp) hwW
      have hzp : z ∉ p := hirr hp hlive
      refine Snaky.WhiteToMoveLoses.won (B.erase z) (z :: W) p hp ?_
      intro x hxp
      have hxz : x ≠ z := by
        intro hxz
        subst x
        exact hzp hxp
      exact (List.mem_erase_of_ne hxz).2 (howns x hxp))
    (fun B W hfree _h ih hzB hzW hirr hBW => by
      refine Snaky.WhiteToMoveLoses.reply (B.erase z) (z :: W) ?_ ?_
      · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
        refine ⟨v, hvN, fun hv => hvB (List.mem_of_mem_erase hv), ?_⟩
        intro hv
        rcases List.mem_cons.1 hv with hvz | hvW'
        · exact hvB (hvz ▸ hzB)
        · exact hvW hvW'
      · intro w hwN hwB' hwW'
        have hwz : w ≠ z := by
          intro hwz
          exact hwW' (hwz ▸ List.mem_cons_self)
        have hwB : w ∉ B := by
          intro hwB
          exact hwB' ((List.mem_erase_of_ne hwz).2 hwB)
        have hwW : w ∉ W := fun h => hwW' (List.mem_cons_of_mem z h)
        have hzW' : z ∉ w :: W := by
          intro hz
          rcases List.mem_cons.1 hz with hzw | hzW'
          · exact hwz hzw.symm
          · exact hzW hzW'
        have hBW' : ∀ ⦃x⦄, x ∈ B → x ∉ w :: W := by
          intro x hxB hxW
          rcases List.mem_cons.1 hxW with hxw | hxW
          · exact hwB (hxw ▸ hxB)
          · exact hBW hxB hxW
        have htrans := ih w hwN hwB hwW hzB hzW' hirr.cons hBW'
        apply blackWins_of_white_subset htrans
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_of_mem z List.mem_cons_self
        · rcases List.mem_cons.1 hx with rfl | hxW
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem z (List.mem_cons_of_mem w hxW))
    hwin hzB hzW hirr hBW

/-- White-to-move companion of `blackWins_transfer_irrelevant`. -/
theorem whiteToMoveLoses_transfer_irrelevant {P : List (List Nat)} {N z : Nat}
    {B W : List Nat} (hlose : Snaky.WhiteToMoveLoses P N B W)
    (hzB : z ∈ B) (hzW : z ∉ W) (hirr : CellIrrelevant P W z)
    (hBW : ∀ ⦃x⦄, x ∈ B → x ∉ W) :
    Snaky.WhiteToMoveLoses P N (B.erase z) (z :: W) := by
  cases hlose with
  | won B W p hp howns =>
      have hlive : ∀ ⦃w⦄, w ∈ W → w ∉ p := by
        intro w hwW hwp
        exact hBW (howns w hwp) hwW
      have hzp : z ∉ p := hirr hp hlive
      refine Snaky.WhiteToMoveLoses.won (B.erase z) (z :: W) p hp ?_
      intro x hxp
      have hxz : x ≠ z := by
        intro hxz
        subst x
        exact hzp hxp
      exact (List.mem_erase_of_ne hxz).2 (howns x hxp)
  | reply B W hfree h =>
      refine Snaky.WhiteToMoveLoses.reply (B.erase z) (z :: W) ?_ ?_
      · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
        refine ⟨v, hvN, fun hv => hvB (List.mem_of_mem_erase hv), ?_⟩
        intro hv
        rcases List.mem_cons.1 hv with hvz | hvW'
        · exact hvB (hvz ▸ hzB)
        · exact hvW hvW'
      · intro w hwN hwB' hwW'
        have hwz : w ≠ z := by
          intro hwz
          exact hwW' (hwz ▸ List.mem_cons_self)
        have hwB : w ∉ B := by
          intro hwB
          exact hwB' ((List.mem_erase_of_ne hwz).2 hwB)
        have hwW : w ∉ W := fun hW => hwW' (List.mem_cons_of_mem z hW)
        have hzW' : z ∉ w :: W := by
          intro hz
          rcases List.mem_cons.1 hz with hzw | hzW'
          · exact hwz hzw.symm
          · exact hzW hzW'
        have hBW' : ∀ ⦃x⦄, x ∈ B → x ∉ w :: W := by
          intro x hxB hxW
          rcases List.mem_cons.1 hxW with hxw | hxW
          · exact hwB (hxw ▸ hxB)
          · exact hBW hxB hxW
        have htrans := blackWins_transfer_irrelevant (h w hwN hwB hwW)
          hzB hzW' hirr.cons hBW'
        apply blackWins_of_white_subset htrans
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_of_mem z List.mem_cons_self
        · rcases List.mem_cons.1 hx with rfl | hxW
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem z (List.mem_cons_of_mem w hxW)

/-- A cell is relevant when it lies in a placement still live against White. -/
def CellRelevant (P : List (List Nat)) (W : List Nat) (x : Nat) : Prop :=
  ∃ p, p ∈ P ∧ x ∈ p ∧ ∀ ⦃w⦄, w ∈ W → w ∉ p

theorem cellIrrelevant_of_not_relevant {P : List (List Nat)} {W : List Nat} {x : Nat}
    (h : ¬ CellRelevant P W x) : CellIrrelevant P W x := by
  intro p hp hlive hxp
  exact h ⟨p, hp, hxp, hlive⟩

/-- Strategy-level relevance normalization (checker rule R2): unless Black has already won,
every Black winning strategy can be replaced by one whose first move lies in a live placement.
The returned `WhiteToMoveLoses` proof certifies that the relevant move itself is winning, not
merely that some relevant legal cell exists. -/
theorem blackWins_has_relevant_winning_move {P : List (List Nat)} {N : Nat}
    {B W : List Nat} (hwin : Snaky.BlackWins P N B W)
    (hBW : ∀ ⦃x⦄, x ∈ B → x ∉ W)
    (hbounded : ∀ ⦃p⦄, p ∈ P → ∀ ⦃x⦄, x ∈ p → x < N)
    (hnotWon : ∀ ⦃p⦄, p ∈ P → ¬ ∀ ⦃x⦄, x ∈ p → x ∈ B) :
    ∃ x, x < N ∧ x ∉ B ∧ x ∉ W ∧ CellRelevant P W x ∧
      Snaky.WhiteToMoveLoses P N (x :: B) W := by
  classical
  exact Snaky.BlackWins.rec
    (motive_1 := fun B W _ =>
      (∀ ⦃x⦄, x ∈ B → x ∉ W) →
      (∀ ⦃p⦄, p ∈ P → ∀ ⦃x⦄, x ∈ p → x < N) →
      (∀ ⦃p⦄, p ∈ P → ¬ ∀ ⦃x⦄, x ∈ p → x ∈ B) →
      ∃ x, x < N ∧ x ∉ B ∧ x ∉ W ∧ CellRelevant P W x ∧
        Snaky.WhiteToMoveLoses P N (x :: B) W)
    (motive_2 := fun B W _ =>
      ∀ z, z ∈ B → z < N → z ∉ W →
      (∀ ⦃x⦄, x ∈ B → x ∉ W) →
      (∀ ⦃p⦄, p ∈ P → ∀ ⦃x⦄, x ∈ p → x < N) →
      (∀ ⦃p⦄, p ∈ P → ¬ ∀ ⦃x⦄, x ∈ p → x ∈ B.erase z) →
      CellIrrelevant P W z →
      ∃ x, x < N ∧ x ∉ B.erase z ∧ x ∉ W ∧ CellRelevant P W x ∧
        Snaky.WhiteToMoveLoses P N (x :: B.erase z) W)
    (fun B W b hbN hbB hbW hlose ih hBW hbounded hnotWon => by
      by_cases hrel : CellRelevant P W b
      · exact ⟨b, hbN, hbB, hbW, hrel, hlose⟩
      · have hnorm := ih b List.mem_cons_self hbN hbW (by
          intro x hxB
          rcases List.mem_cons.1 hxB with rfl | hxB
          · exact hbW
          · exact hBW hxB) hbounded (by
          intro p hp howns
          apply hnotWon hp
          simpa using howns) (cellIrrelevant_of_not_relevant hrel)
        simpa using hnorm)
    (fun B W p hp howns z hzB _hzN _hzW hBW _hbounded hnotWon hirr => by
      have hlive : ∀ ⦃w⦄, w ∈ W → w ∉ p := by
        intro w hwW hwp
        exact hBW (howns w hwp) hwW
      have hzp : z ∉ p := hirr hp hlive
      exfalso
      apply hnotWon hp
      intro x hxp
      have hxz : x ≠ z := by
        intro hxz
        subst x
        exact hzp hxp
      exact (List.mem_erase_of_ne hxz).2 (howns x hxp))
    (fun B W hfree _h ih z hzB _hzN hzW hBW hbounded hnotWon hirr => by
      obtain ⟨v, hvN, hvB, hvW⟩ := hfree
      have hBWv : ∀ ⦃x⦄, x ∈ B → x ∉ v :: W := by
        intro x hxB hxW
        rcases List.mem_cons.1 hxW with hxv | hxW
        · exact hvB (hxv ▸ hxB)
        · exact hBW hxB hxW
      have hnotWonB : ∀ ⦃p⦄, p ∈ P → ¬ ∀ ⦃x⦄, x ∈ p → x ∈ B := by
        intro p hp howns
        have hlive : ∀ ⦃w⦄, w ∈ W → w ∉ p := by
          intro w hwW hwp
          exact hBW (howns hwp) hwW
        have hzp : z ∉ p := hirr hp hlive
        apply hnotWon hp
        intro x hxp
        have hxz : x ≠ z := by
          intro hxz
          subst x
          exact hzp hxp
        exact (List.mem_erase_of_ne hxz).2 (howns hxp)
      obtain ⟨x, hxN, hxB, hxWv, hrel, hxlose⟩ :=
        ih v hvN hvB hvW hBWv hbounded hnotWonB
      have hxz : x ≠ z := fun hxz => hxB (hxz ▸ hzB)
      have hzWv : z ∉ v :: W := by
        intro hz
        rcases List.mem_cons.1 hz with hzv | hzW'
        · exact hvB (hzv ▸ hzB)
        · exact hzW hzW'
      have hBWx : ∀ ⦃y⦄, y ∈ x :: B → y ∉ v :: W := by
        intro y hyB hyW
        rcases List.mem_cons.1 hyB with rfl | hyB
        · exact hxWv hyW
        · exact hBWv hyB hyW
      have htrans := whiteToMoveLoses_transfer_irrelevant hxlose
        (List.mem_cons_of_mem x hzB) hzWv hirr.cons hBWx
      have htrans' : Snaky.WhiteToMoveLoses P N (x :: B.erase z) (z :: v :: W) := by
        simpa [List.erase_cons, hxz] using htrans
      refine ⟨x, hxN, fun hx => hxB (List.mem_of_mem_erase hx), ?_, ?_, ?_⟩
      · exact fun hxW => hxWv (List.mem_cons_of_mem v hxW)
      · obtain ⟨p, hp, hxp, hlive⟩ := hrel
        exact ⟨p, hp, hxp, fun _ hwW => hlive (List.mem_cons_of_mem v hwW)⟩
      · apply whiteToMoveLoses_of_white_subset htrans'
        intro y hyW
        exact List.mem_cons_of_mem z (List.mem_cons_of_mem v hyW))
    hwin hBW hbounded hnotWon

end PositionalGames.Breaker
