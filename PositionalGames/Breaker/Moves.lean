import PositionalGames.Breaker.Semantics
import PositionalGames.Breaker.Symmetry

-- Lean 4.36 resolves `==` / list membership on `Nat` and `UInt8` through order-package
-- instances that depend on `Classical.choice`; keep the decidable-equality instances.
attribute [local instance high] instBEqOfDecidableEq instLawfulBEq

/-!
# Soundness infrastructure for checked move nodes

An accepted `M` node has three independently useful facts: every decoded move/reply is
legal, every relevant Black move is explicit up to symmetry, and every explicit child is
accepted.  This module exposes those facts and combines them with rules R1--R3.

The node induction records `PositionSafe`, not merely `¬ BlackWins`: the checker also rules
out an already-completed Black placement.  That stronger first component is needed when a
stored White reply is `91` (pass), because `WhiteToMoveLoses.won` need not itself produce a
`BlackWins` value at a full Black-to-move board.
-/
namespace PositionalGames.Breaker

/-- Black has not already completed a winning placement. -/
def NoBlackPlacement (P : List (List Nat)) (B : List Nat) : Prop :=
  ∀ p, p ∈ P → ¬ ∀ x, x ∈ p → x ∈ B

/-- The two semantic conclusions established at every accepted checker node. -/
def PositionSafe (P : List (List Nat)) (N : Nat) (B W : List Nat) : Prop :=
  NoBlackPlacement P B ∧ ¬ Snaky.BlackWins P N B W

/-- Validation of an `M` payload exposes legality of every stored Black move and White
reply.  Distinctness is checked too, but is not needed by the semantic argument. -/
theorem moveEntriesValidAux_entry {free used : Nat} {entries : List MoveEntry}
    (hvalid : moveEntriesValidAux free used entries = true) {e : MoveEntry}
    (he : e ∈ entries) :
    mem e.black free = true ∧
      (e.white = 91 ∨ (mem e.white free = true ∧ e.white ≠ e.black)) := by
  induction entries generalizing used with
  | nil => simp at he
  | cons a entries ih =>
      simp only [moveEntriesValidAux, Bool.and_eq_true, Bool.not_eq_true'] at hvalid
      rcases hvalid with ⟨⟨⟨haFree, _haUnused⟩, haWhite⟩, htail⟩
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨haFree, ?_⟩
        rcases Bool.or_eq_true_iff.mp haWhite with hpass | hreply
        · exact Or.inl (beq_iff_eq.mp hpass)
        · simp only [Bool.and_eq_true, bne_iff_ne] at hreply
          exact Or.inr hreply
      · exact ih htail he

theorem checkMoveEntries_valid {syms : Array (Array Nat)} {N free rel B W : Nat}
    {entries : List MoveEntry} {next : Nat → Nat → Nat → Bool}
    (h : checkMoveEntries syms N free rel B W entries next = true) :
    moveEntriesValidAux free 0 entries = true := by
  simp only [checkMoveEntries, Bool.and_eq_true] at h
  exact h.1.1

theorem checkMoveEntries_cover {syms : Array (Array Nat)} {N free rel B W : Nat}
    {entries : List MoveEntry} {next : Nat → Nat → Nat → Bool}
    (h : checkMoveEntries syms N free rel B W entries next = true) :
    moveEntriesCover syms N B W rel (moveMask entries) = true := by
  simp only [checkMoveEntries, Bool.and_eq_true] at h
  exact h.1.2

theorem checkMoveEntries_child {syms : Array (Array Nat)} {N free rel B W : Nat}
    {entries : List MoveEntry} {next : Nat → Nat → Nat → Bool}
    (h : checkMoveEntries syms N free rel B W entries next = true)
    {e : MoveEntry} (he : e ∈ entries) :
    next e.child (B ||| bit e.black)
      (if e.white == 91 then W else W ||| bit e.white) = true := by
  have hall : entries.all (fun e =>
      let W' := if e.white == 91 then W else W ||| bit e.white
      next e.child (B ||| bit e.black) W') = true := by
    simp only [checkMoveEntries, Bool.and_eq_true] at h
    exact h.2
  exact List.all_eq_true.mp hall e he

theorem moveEntriesCover_sound {syms : Array (Array Nat)} {N B W rel moves : Nat}
    (h : moveEntriesCover syms N B W rel moves = true) {c : Nat}
    (hcN : c < N) (hcrel : mem c rel = true) :
    mem c moves = true ∨ symmetryCovers syms N B W c moves = true := by
  unfold moveEntriesCover at h
  have hc := List.all_eq_true.mp h c (List.mem_range.mpr hcN)
  rw [hcrel] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  exact Bool.or_eq_true_iff.mp hc

/-- A semantically relevant legal move is present in the checker's `rel` bitmask. -/
theorem cellRelevant_mem_checkerRel {P : List (List Nat)} {N c : Nat} {B W : List Nat}
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    (hcN : c < N) (hcB : c ∉ B) (hcW : c ∉ W)
    (hrel : CellRelevant P W c) :
    mem c
      (((P.map mask).toArray.filter fun p => p &&& mask W == 0).foldl
          (fun x y => x ||| y) 0 &&&
        ((bit N - 1) ^^^ (mask B ||| mask W))) = true := by
  obtain ⟨p, hpP, hcp, hlive⟩ := hrel
  have hpmapped : mask p ∈ (P.map mask).toArray := by
    rw [List.mem_toArray, List.mem_map]
    exact ⟨p, hpP, rfl⟩
  have hpfilter : mask p ∈
      (P.map mask).toArray.filter (fun q => q &&& mask W == 0) := by
    rw [Array.mem_filter]
    refine ⟨hpmapped, ?_⟩
    have hz : mask p &&& mask W = 0 :=
      (mask_and_eq_zero_iff p W).2 (fun {_} hw => hlive hw)
    simp [hz]
  have hcUnion : mem c
      (((P.map mask).toArray.filter fun q => q &&& mask W == 0).foldl
        (fun x y => x ||| y) 0) = true :=
    (mem_array_foldl_or_eq_true_iff c _).2
      ⟨mask p, hpfilter, (mem_mask_eq_true_iff c p).2 hcp⟩
  have hcFree : mem c ((bit N - 1) ^^^ (mask B ||| mask W)) = true :=
    (mem_free_eq_true_iff hB hW).2 ⟨hcN, hcB, hcW⟩
  rw [mem_and, hcUnion, hcFree]
  rfl

/-- Failure of the checker's initial live-owned guard implies that Black has not already
completed a placement. -/
theorem noBlackPlacement_of_guard {P : List (List Nat)} {B W : List Nat}
    (hBW : ∀ x ∈ B, x ∉ W)
    (hguard :
      (((P.map mask).toArray.filter fun p => p &&& mask W == 0).any
        fun p => p &&& mask B == p) = false) :
    NoBlackPlacement P B := by
  intro p hpP howns
  have hpmapped : mask p ∈ (P.map mask).toArray := by
    rw [List.mem_toArray, List.mem_map]
    exact ⟨p, hpP, rfl⟩
  have hlive : ∀ {w}, w ∈ W → w ∉ p := by
    intro w hwW hwp
    exact hBW w (howns w hwp) hwW
  have hpfilter : mask p ∈
      (P.map mask).toArray.filter (fun q => q &&& mask W == 0) := by
    rw [Array.mem_filter]
    refine ⟨hpmapped, ?_⟩
    have hz : mask p &&& mask W = 0 :=
      (mask_and_eq_zero_iff p W).2 (fun {_} hw => hlive hw)
    simp [hz]
  obtain ⟨i, hi, hip⟩ := Array.getElem_of_mem hpfilter
  have hfalse := (Array.any_eq_false.mp hguard) i hi
  apply hfalse
  rw [hip]
  have hsub : mask p &&& mask B = mask p :=
    (mask_and_eq_mask_iff p B).2 (fun {_} hx => howns _ hx)
  simp [hsub]

/-- Rules R1--R3 turn an accepted `M` payload whose children are safe into a Breaker win at
the current position. -/
theorem checkMoveEntries_sound {P : List (List Nat)} {N : Nat} {B W : List Nat}
    {syms : Array (Array Nat)} {entries : List MoveEntry}
    {next : Nat → Nat → Nat → Bool}
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    (hBW : ∀ x ∈ B, x ∉ W)
    (hP : ∀ p ∈ P, ∀ x ∈ p, x < N)
    (hsyms : ∀ g, g ∈ syms →
      ∃ ginv, GameSymmetry P N (fun x => g[x]!) ginv)
    (hnotWon : NoBlackPlacement P B)
    (hcheck :
      checkMoveEntries syms N ((bit N - 1) ^^^ (mask B ||| mask W))
        (((P.map mask).toArray.filter fun p => p &&& mask W == 0).foldl
          (fun x y => x ||| y) 0 &&&
          ((bit N - 1) ^^^ (mask B ||| mask W)))
        (mask B) (mask W) entries next = true)
    (hchildren : ∀ e ∈ entries,
      PositionSafe P N (e.black :: B)
        (if e.white = 91 then W else e.white :: W)) :
    ¬ Snaky.BlackWins P N B W := by
  intro hwin
  obtain ⟨c, hcN, hcB, hcW, hcrel, hcloses⟩ :=
    blackWins_has_relevant_winning_move hwin hBW hP
      (by simpa [NoBlackPlacement] using hnotWon)
  have hcRelMask := cellRelevant_mem_checkerRel hB hW hcN hcB hcW hcrel
  have hcover := moveEntriesCover_sound (checkMoveEntries_cover hcheck) hcN hcRelMask
  obtain ⟨x, hxmask, hxloses⟩ :
      ∃ x, mem x (moveMask entries) = true ∧
        Snaky.WhiteToMoveLoses P N (x :: B) W := by
    rcases hcover with hexplicit | hsymmetry
    · exact ⟨c, hexplicit, hcloses⟩
    · exact symmetryCovers_whiteToMoveLoses hB hW hsyms hsymmetry hcloses hcN
  obtain ⟨e, he, heb⟩ := (mem_moveMask_eq_true_iff x entries).1 hxmask
  subst x
  have hvalid := moveEntriesValidAux_entry (checkMoveEntries_valid hcheck) he
  have hsafe := hchildren e he
  cases hxloses with
  | won _ _ p hp howns =>
      have hnp : ∀ p, p ∈ P → ¬ ∀ x, x ∈ p → x ∈ e.black :: B := by
        simpa [NoBlackPlacement] using hsafe.1
      exact hnp p hp howns
  | reply _ _ hfree hreply =>
      by_cases hpass : e.white = 91
      · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
        have hwinAfterPass : Snaky.BlackWins P N (e.black :: B) W :=
          blackWins_remove_white (hreply v hvN hvB hvW)
        have hno : ¬ Snaky.BlackWins P N (e.black :: B) W := by
          simpa [PositionSafe, hpass] using hsafe.2
        exact hno hwinAfterPass
      · rcases hvalid.2 with hpass' | hwhite
        · exact False.elim (hpass hpass')
        · have hwFree := (mem_free_eq_true_iff hB hW).1 hwhite.1
          have hwB : e.white ∉ e.black :: B := by
            simp [hwhite.2, hwFree.2.1]
          have hwinAfterReply := hreply e.white hwFree.1 hwB hwFree.2.2
          have hno : ¬ Snaky.BlackWins P N (e.black :: B) (e.white :: W) := by
            simpa [PositionSafe, hpass] using hsafe.2
          exact hno hwinAfterReply

end PositionalGames.Breaker
