import PositionalGames.Game

/-!
# Pairing strategies for Breaker

An abstract pairing covers every placement which is still live.  Its endpoints are free,
on the board, distinct, and every endpoint has a unique mate.  This is the semantic core
of the checker's `P` (paving) nodes.
-/
namespace PositionalGames.Breaker

/-- The invariant carried by a Breaker pairing strategy at a position where Black moves. -/
structure Pairing (P : List (List Nat)) (N : Nat) (B W : List Nat)
    (mate : Nat → Nat → Prop) : Prop where
  ne {x y} : mate x y → x ≠ y
  symm {x y} : mate x y → mate y x
  unique {x y z} : mate x y → mate x z → y = z
  bounded {x y} : mate x y → x < N ∧ y < N
  free {x y} : mate x y → x ∉ B ∧ x ∉ W ∧ y ∉ B ∧ y ∉ W
  disjoint {x} : x ∈ B → x ∉ W
  covers {p} : p ∈ P → (∀ {w}, w ∈ W → w ∉ p) →
    ∃ x y, mate x y ∧ x ∈ p ∧ y ∈ p

/-- What the pairing invariant must provide after Black has moved. -/
structure PairingReply (P : List (List Nat)) (N : Nat) (B W : List Nat) : Prop where
  notWon : ∀ {p}, p ∈ P → (∀ x, x ∈ p → x ∈ B) → False
  reply : (∃ w, w < N ∧ w ∉ B ∧ w ∉ W) →
    ∃ w, w < N ∧ w ∉ B ∧ w ∉ W ∧
      ∃ mate, Pairing P N B (w :: W) mate

theorem Pairing.after_paired_move {P : List (List Nat)} {N b : Nat} {B W : List Nat}
    {mate : Nat → Nat → Prop} (h : Pairing P N B W mate)
    (hbB : b ∉ B) (hbW : b ∉ W) {w : Nat} (hbw : mate b w) :
    w < N ∧ w ∉ b :: B ∧ w ∉ W ∧
      Pairing P N (b :: B) (w :: W)
        (fun x y => mate x y ∧ x ≠ b ∧ y ≠ b) := by
  have hwN := (h.bounded hbw).2
  have hwB := (h.free hbw).2.2.1
  have hwW := (h.free hbw).2.2.2
  have hwb := (h.ne hbw).symm
  refine ⟨hwN, ?_, hwW, ?_⟩
  · intro hw
    rcases List.mem_cons.1 hw with hEq | hw
    · exact hwb hEq
    · exact hwB hw
  · constructor
    · intro x y hxy
      exact h.ne hxy.1
    · intro x y hxy
      exact ⟨h.symm hxy.1, hxy.2.2, hxy.2.1⟩
    · intro x y z hxy hxz
      exact h.unique hxy.1 hxz.1
    · intro x y hxy
      exact h.bounded hxy.1
    · intro x y hxy
      obtain ⟨hxB, hxW, hyB, hyW⟩ := h.free hxy.1
      have hxw : x ≠ w := by
        intro hx
        subst x
        have : y = b := h.unique hxy.1 (h.symm hbw)
        exact hxy.2.2 this
      have hyw : y ≠ w := by
        intro hy
        subst y
        have : x = b := h.unique (h.symm hxy.1) (h.symm hbw)
        exact hxy.2.1 this
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [List.mem_cons] using And.intro hxy.2.1 hxB
      · simpa [List.mem_cons] using And.intro hxw hxW
      · simpa [List.mem_cons] using And.intro hxy.2.2 hyB
      · simpa [List.mem_cons] using And.intro hyw hyW
    · intro x hxB'
      rcases List.mem_cons.1 hxB' with rfl | hxB
      · intro hxW'
        rcases List.mem_cons.1 hxW' with hxw | hxW'
        · exact hwb hxw.symm
        · exact hbW hxW'
      · have hxW := h.disjoint hxB
        have hxw : x ≠ w := by
          intro hx
          subst x
          exact hwB hxB
        simpa [List.mem_cons] using And.intro hxw hxW
    · intro p hp hlive
      have hliveOld : ∀ {z}, z ∈ W → z ∉ p := by
        intro z hzW
        exact hlive (List.mem_cons_of_mem _ hzW)
      obtain ⟨x, y, hxy, hxp, hyp⟩ := h.covers hp hliveOld
      have hxb : x ≠ b := by
        intro hx
        subst x
        have : y = w := h.unique hxy hbw
        subst y
        exact hlive List.mem_cons_self hyp
      have hyb : y ≠ b := by
        intro hy
        subst y
        have : x = w := h.unique (h.symm hxy) hbw
        subst x
        exact hlive List.mem_cons_self hxp
      exact ⟨x, y, ⟨hxy, hxb, hyb⟩, hxp, hyp⟩

theorem Pairing.after_unpaired_move {P : List (List Nat)} {N b w : Nat} {B W : List Nat}
    {mate : Nat → Nat → Prop} (h : Pairing P N B W mate)
    (hunpaired : ¬ ∃ y, mate b y) (hbW : b ∉ W)
    (hwN : w < N) (hwB : w ∉ b :: B) (hwW : w ∉ W) :
    Pairing P N (b :: B) (w :: W)
      (fun x y => mate x y ∧ x ≠ w ∧ y ≠ w) := by
  constructor
  · intro x y hxy
    exact h.ne hxy.1
  · intro x y hxy
    exact ⟨h.symm hxy.1, hxy.2.2, hxy.2.1⟩
  · intro x y z hxy hxz
    exact h.unique hxy.1 hxz.1
  · intro x y hxy
    exact h.bounded hxy.1
  · intro x y hxy
    obtain ⟨hxB, hxW, hyB, hyW⟩ := h.free hxy.1
    have hxb : x ≠ b := by
      intro hx
      subst x
      exact hunpaired ⟨y, hxy.1⟩
    have hyb : y ≠ b := by
      intro hy
      subst y
      exact hunpaired ⟨x, h.symm hxy.1⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [List.mem_cons] using And.intro hxb hxB
    · simpa [List.mem_cons] using And.intro hxy.2.1 hxW
    · simpa [List.mem_cons] using And.intro hyb hyB
    · simpa [List.mem_cons] using And.intro hxy.2.2 hyW
  · intro x hxB'
    rcases List.mem_cons.1 hxB' with rfl | hxB
    · have hxw : x ≠ w := by
        intro hEq
        subst w
        exact hwB List.mem_cons_self
      simpa [List.mem_cons] using And.intro hxw hbW
    · have hxW := h.disjoint hxB
      have hxw : x ≠ w := by
        intro hEq
        subst x
        exact hwB (List.mem_cons_of_mem _ hxB)
      simpa [List.mem_cons] using And.intro hxw hxW
  · intro p hp hlive
    have hliveOld : ∀ {z}, z ∈ W → z ∉ p := by
      intro z hzW
      exact hlive (List.mem_cons_of_mem _ hzW)
    obtain ⟨x, y, hxy, hxp, hyp⟩ := h.covers hp hliveOld
    have hxw : x ≠ w := by
      intro hx
      subst x
      exact hlive List.mem_cons_self hxp
    have hyw : y ≠ w := by
      intro hy
      subst y
      exact hlive List.mem_cons_self hyp
    exact ⟨x, y, ⟨hxy, hxw, hyw⟩, hxp, hyp⟩

theorem Pairing.toReply {P : List (List Nat)} {N b : Nat} {B W : List Nat}
    {mate : Nat → Nat → Prop} (h : Pairing P N B W mate)
    (hbB : b ∉ B) (hbW : b ∉ W) : PairingReply P N (b :: B) W := by
  constructor
  · intro p hp hsub
    have hlive : ∀ {w}, w ∈ W → w ∉ p := by
      intro w hwW hwp
      rcases List.mem_cons.1 (hsub w hwp) with rfl | hwB
      · exact hbW hwW
      · exact h.disjoint hwB hwW
    obtain ⟨x, y, hxy, hxp, hyp⟩ := h.covers hp hlive
    have hxb : x = b := by
      rcases List.mem_cons.1 (hsub x hxp) with hEq | hxB
      · exact hEq
      · exact False.elim ((h.free hxy).1 hxB)
    have hyb : y = b := by
      rcases List.mem_cons.1 (hsub y hyp) with hEq | hyB
      · exact hEq
      · exact False.elim ((h.free hxy).2.2.1 hyB)
    exact h.ne hxy (hxb.trans hyb.symm)
  · intro hfree
    classical
    by_cases hpaired : ∃ w, mate b w
    · obtain ⟨w, hbw⟩ := hpaired
      obtain ⟨hwN, hwB, hwW, hnext⟩ := h.after_paired_move hbB hbW hbw
      exact ⟨w, hwN, hwB, hwW, _, hnext⟩
    · obtain ⟨w, hwN, hwB, hwW⟩ := hfree
      exact ⟨w, hwN, hwB, hwW, _, h.after_unpaired_move hpaired hbW hwN hwB hwW⟩

/-- A disjoint pairing of every live placement is a winning Breaker strategy. -/
theorem pairingStrategy {P : List (List Nat)} {N : Nat} {B W : List Nat}
    {mate : Nat → Nat → Prop} (hpair : Pairing P N B W mate) :
    ¬ Snaky.BlackWins P N B W := by
  intro hwin
  exact Snaky.BlackWins.rec
    (motive_1 := fun B W _ => ∀ mate, Pairing P N B W mate → False)
    (motive_2 := fun B W _ => PairingReply P N B W → False)
    (fun B W b _hb hbB hbW _h ih mate h => ih (h.toReply hbB hbW))
    (fun _B _W _p hp hsub h => h.notWon hp hsub)
    (fun _B _W hfree _h ih ready => by
      obtain ⟨w, hwN, hwB, hwW, mate, hmate⟩ := ready.reply hfree
      exact ih w hwN hwB hwW mate hmate)
    hwin mate hpair

end PositionalGames.Breaker
