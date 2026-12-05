import PositionalGames.Breaker.Bitmask

-- Lean 4.36 resolves `==` / list membership on `Nat` and `UInt8` through order-package
-- instances that depend on `Classical.choice`; keep the decidable-equality instances.
attribute [local instance high] instBEqOfDecidableEq instLawfulBEq

/-!
# Symmetries of Maker--Breaker games

This module isolates the semantic part of checker rule R3.  A board symmetry is represented
by mutually inverse maps on the bounded cells which send every winning placement to another
winning placement.  The game trees transport along such a symmetry whenever the Black and
White cell sets are its images.
-/
namespace PositionalGames.Breaker

/-- `CellListImage g xs ys` says that `ys`, viewed as a set of cells, is the image of `xs`
under `g`.  Order and duplicate entries are deliberately irrelevant, just as they are in the
game semantics. -/
def CellListImage (g : Nat → Nat) (xs ys : List Nat) : Prop :=
  ∀ z, z ∈ ys ↔ ∃ x, x ∈ xs ∧ g x = z

theorem CellListImage.cons {g : Nat → Nat} {xs ys : List Nat} (h : CellListImage g xs ys)
    (x : Nat) : CellListImage g (x :: xs) (g x :: ys) := by
  intro z
  constructor
  · intro hz
    rcases List.mem_cons.1 hz with hz | hz
    · exact ⟨x, List.mem_cons_self, hz.symm⟩
    · obtain ⟨y, hy, hgy⟩ := (h z).1 hz
      exact ⟨y, List.mem_cons_of_mem x hy, hgy⟩
  · rintro ⟨y, hy, hgy⟩
    rcases List.mem_cons.1 hy with hy | hy
    · subst y
      exact hgy ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem (g x) ((h z).2 ⟨y, hy, hgy⟩)

/-- The data needed to transport a game tree through a board symmetry.  Placements are
compared as sets of cells, so a geometric symmetry need not preserve their list order. -/
structure GameSymmetry (P : List (List Nat)) (N : Nat) (g ginv : Nat → Nat) : Prop where
  map_lt {x : Nat} : x < N → g x < N
  inv_lt {x : Nat} : x < N → ginv x < N
  left_inv {x : Nat} : x < N → ginv (g x) = x
  right_inv {x : Nat} : x < N → g (ginv x) = x
  map_placement {p : List Nat} : p ∈ P →
    ∃ q, q ∈ P ∧ CellListImage g p q

theorem GameSymmetry.image_not_mem {P : List (List Nat)} {N : Nat} {g ginv : Nat → Nat}
    (hsym : GameSymmetry P N g ginv) {xs ys : List Nat} {x : Nat}
    (hxs : ∀ y ∈ xs, y < N) (hxN : x < N)
    (himage : CellListImage g xs ys) (hx : x ∉ xs) :
    g x ∉ ys := by
  intro hgx
  obtain ⟨y, hy, hgy⟩ := (himage (g x)).1 hgx
  apply hx
  have hyx : y = x := calc
    y = ginv (g y) := (hsym.left_inv (hxs y hy)).symm
    _ = ginv (g x) := congrArg ginv hgy
    _ = x := hsym.left_inv hxN
  exact hyx ▸ hy

/-- A Black winning tree transports through a symmetry to any lists representing the image
position. -/
theorem GameSymmetry.blackWins_image {P : List (List Nat)} {N : Nat} {g ginv : Nat → Nat}
    (hsym : GameSymmetry P N g ginv) {B W : List Nat}
    (hwin : Snaky.BlackWins P N B W)
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    {B' W' : List Nat} (hBimage : CellListImage g B B')
    (hWimage : CellListImage g W W') :
    Snaky.BlackWins P N B' W' := by
  exact Snaky.BlackWins.rec
    (motive_1 := fun B W _ =>
      (∀ x ∈ B, x < N) → (∀ x ∈ W, x < N) →
      ∀ {B' W'}, CellListImage g B B' → CellListImage g W W' →
        Snaky.BlackWins P N B' W')
    (motive_2 := fun B W _ =>
      (∀ x ∈ B, x < N) → (∀ x ∈ W, x < N) →
      ∀ {B' W'}, CellListImage g B B' → CellListImage g W W' →
        Snaky.WhiteToMoveLoses P N B' W')
    (fun B W b hbN hbB hbW _h ih hB hW B' W' hBimage hWimage => by
      refine Snaky.BlackWins.move B' W' (g b) (hsym.map_lt hbN) ?_ ?_ ?_
      · exact hsym.image_not_mem hB hbN hBimage hbB
      · exact hsym.image_not_mem hW hbN hWimage hbW
      · apply ih
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hbN
          · exact hB x hx
        · exact hW
        · exact hBimage.cons b
        · exact hWimage)
    (fun B W p hp howns hB _hW B' W' hBimage _hWimage => by
      obtain ⟨q, hqP, hpq⟩ := hsym.map_placement hp
      refine Snaky.WhiteToMoveLoses.won B' W' q hqP ?_
      intro z hzq
      obtain ⟨x, hxp, hgxz⟩ := (hpq z).1 hzq
      exact (hBimage z).2 ⟨x, howns x hxp, hgxz⟩)
    (fun B W hfree _h ih hB hW B' W' hBimage hWimage => by
      refine Snaky.WhiteToMoveLoses.reply B' W' ?_ ?_
      · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
        exact ⟨g v, hsym.map_lt hvN, hsym.image_not_mem hB hvN hBimage hvB,
          hsym.image_not_mem hW hvN hWimage hvW⟩
      · intro w hwN hwB' hwW'
        let v := ginv w
        have hvN : v < N := hsym.inv_lt hwN
        have hvB : v ∉ B := by
          intro hvB
          apply hwB'
          exact (hBimage w).2 ⟨v, hvB, hsym.right_inv hwN⟩
        have hvW : v ∉ W := by
          intro hvW
          apply hwW'
          exact (hWimage w).2 ⟨v, hvW, hsym.right_inv hwN⟩
        have hnext := ih v hvN hvB hvW hB (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hvN
          · exact hW x hx) hBimage (hWimage.cons v)
        simpa [v, hsym.right_inv hwN] using hnext)
    hwin hB hW hBimage hWimage

/-- White-to-move companion of `GameSymmetry.blackWins_image`. -/
theorem GameSymmetry.whiteToMoveLoses_image {P : List (List Nat)} {N : Nat}
    {g ginv : Nat → Nat} (hsym : GameSymmetry P N g ginv) {B W : List Nat}
    (hlose : Snaky.WhiteToMoveLoses P N B W)
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    {B' W' : List Nat} (hBimage : CellListImage g B B')
    (hWimage : CellListImage g W W') :
    Snaky.WhiteToMoveLoses P N B' W' := by
  cases hlose with
  | won B W p hp howns =>
      obtain ⟨q, hqP, hpq⟩ := hsym.map_placement hp
      refine Snaky.WhiteToMoveLoses.won B' W' q hqP ?_
      intro z hzq
      obtain ⟨x, hxp, hgxz⟩ := (hpq z).1 hzq
      exact (hBimage z).2 ⟨x, howns x hxp, hgxz⟩
  | reply B W hfree h =>
      refine Snaky.WhiteToMoveLoses.reply B' W' ?_ ?_
      · obtain ⟨v, hvN, hvB, hvW⟩ := hfree
        exact ⟨g v, hsym.map_lt hvN, hsym.image_not_mem hB hvN hBimage hvB,
          hsym.image_not_mem hW hvN hWimage hvW⟩
      · intro w hwN hwB' hwW'
        let v := ginv w
        have hvN : v < N := hsym.inv_lt hwN
        have hvB : v ∉ B := by
          intro hvB
          apply hwB'
          exact (hBimage w).2 ⟨v, hvB, hsym.right_inv hwN⟩
        have hvW : v ∉ W := by
          intro hvW
          apply hwW'
          exact (hWimage w).2 ⟨v, hvW, hsym.right_inv hwN⟩
        have hnext := hsym.blackWins_image (h v hvN hvB hvW) hB (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hvN
          · exact hW x hx) hBimage (hWimage.cons v)
        simpa [v, hsym.right_inv hwN] using hnext

/-- Checker-facing form of R3: if a symmetry fixes the current Black and White cell sets,
then a winning first move `c` is transported to the stored representative `g c`. -/
theorem GameSymmetry.whiteToMoveLoses_fixed_move {P : List (List Nat)} {N : Nat}
    {g ginv : Nat → Nat} (hsym : GameSymmetry P N g ginv) {B W : List Nat} {c : Nat}
    (hlose : Snaky.WhiteToMoveLoses P N (c :: B) W)
    (hcN : c < N) (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    (hBfixed : CellListImage g B B) (hWfixed : CellListImage g W W) :
    Snaky.WhiteToMoveLoses P N (g c :: B) W := by
  apply hsym.whiteToMoveLoses_image hlose
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hcN
    · exact hB x hx
  · exact hW
  · exact hBfixed.cons c
  · exact hWfixed

/-- Equality of the checker's permuted bitmask with another list's mask gives the exact
set-image relation between the two represented cell lists. -/
theorem cellListImage_of_permute_mask_eq_to {g : Array Nat} {N : Nat} {xs ys : List Nat}
    (hxs : ∀ x ∈ xs, x < N) (himage : permute g N (mask xs) = mask ys) :
    CellListImage (fun x => g[x]!) xs ys := by
  intro z
  constructor
  · intro hz
    have hzmask : mem z (mask ys) = true := (mem_mask_eq_true_iff z ys).2 hz
    have hzperm : mem z (permute g N (mask xs)) = true := by
      rw [himage]
      exact hzmask
    obtain ⟨x, hxN, hxmask, hgxz⟩ := (mem_permute_eq_true_iff z g N (mask xs)).1 hzperm
    exact ⟨x, (mem_mask_eq_true_iff x xs).1 hxmask, hgxz⟩
  · rintro ⟨x, hx, hgxz⟩
    have hxmask : mem x (mask xs) = true := (mem_mask_eq_true_iff x xs).2 hx
    have hzperm : mem z (permute g N (mask xs)) = true :=
      (mem_permute_eq_true_iff z g N (mask xs)).2 ⟨x, hxs x hx, hxmask, hgxz⟩
    have hzmask : mem z (mask ys) = true := by
      rw [← himage]
      exact hzperm
    exact (mem_mask_eq_true_iff z ys).1 hzmask

/-- Equality of the checker's permuted bitmask with the original mask says exactly that
the represented cell list is fixed as a set by the array action. -/
theorem cellListImage_of_permute_mask_eq {g : Array Nat} {N : Nat} {xs : List Nat}
    (hxs : ∀ x ∈ xs, x < N) (hfix : permute g N (mask xs) = mask xs) :
    CellListImage (fun x => g[x]!) xs xs :=
  cellListImage_of_permute_mask_eq_to hxs hfix

/-- An accepted forward/inverse array-pair check supplies the abstract game symmetry used
by the strategy transport proof. -/
theorem symmetryPairValid_sound {P : List (List Nat)} {N : Nat} {g ginv : Array Nat}
    (hP : ∀ p ∈ P, ∀ x ∈ p, x < N)
    (h : symmetryPairValid ((P.map mask).toArray) N g ginv = true) :
    GameSymmetry P N (fun x => g[x]!) (fun x => ginv[x]!) := by
  simp only [symmetryPairValid, Bool.and_eq_true, beq_iff_eq] at h
  have hcells := h.1.2
  have hplacements := h.2
  constructor
  · intro x hx
    have hxall := (List.all_eq_true.mp hcells) x (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxall
    exact hxall.1.1.1
  · intro x hx
    have hxall := (List.all_eq_true.mp hcells) x (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxall
    exact hxall.1.1.2
  · intro x hx
    have hxall := (List.all_eq_true.mp hcells) x (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxall
    exact hxall.1.2
  · intro x hx
    have hxall := (List.all_eq_true.mp hcells) x (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxall
    exact hxall.2
  · intro p hp
    have hpmem : mask p ∈ (P.map mask).toArray := by
      rw [List.mem_toArray, List.mem_map]
      exact ⟨p, hp, rfl⟩
    have hpvalid := (Array.all_eq_true_iff_forall_mem.mp hplacements) (mask p) hpmem
    obtain ⟨i, hi, himage⟩ := Array.any_eq_true.mp hpvalid
    have hqmem := Array.getElem_mem hi
    rw [List.mem_toArray, List.mem_map] at hqmem
    obtain ⟨q, hqP, hqmask⟩ := hqmem
    simp only [beq_iff_eq] at himage
    rw [← hqmask] at himage
    exact ⟨q, hqP, cellListImage_of_permute_mask_eq_to
      (fun x hx => hP p hp x hx) himage⟩

/-- The startup bound check exposes the board-cell invariant for every placement. -/
theorem placementsBounded_sound {P : List (List Nat)} {N : Nat}
    (h : placementsBounded P N = true) : ∀ p ∈ P, ∀ x ∈ p, x < N := by
  intro p hp x hx
  have hpvalid := (List.all_eq_true.mp h) p hp
  simpa using (List.all_eq_true.mp hpvalid) x hx

/-- Validation of the entire checker symmetry table discharges the premise required by
`symmetryCovers_whiteToMoveLoses`. -/
theorem symmetriesValid_sound {P : List (List Nat)} {N : Nat} {syms : Array (Array Nat)}
    (hP : ∀ p ∈ P, ∀ x ∈ p, x < N)
    (h : symmetriesValid syms ((P.map mask).toArray) N = true) :
    ∀ g, g ∈ syms → ∃ ginv, GameSymmetry P N (fun x => g[x]!) ginv := by
  intro g hg
  have hgvalid := (Array.all_eq_true_iff_forall_mem.mp h) g hg
  obtain ⟨i, hi, hpair⟩ := Array.any_eq_true.mp hgvalid
  exact ⟨fun x => syms[i][x]!, symmetryPairValid_sound hP hpair⟩

/-- The Boolean symmetry-cover test exposes a symmetry fixing both represented positions
and mapping the queried move to one recorded in `moves`, provided every checker array has
already been validated as an abstract game symmetry. -/
theorem symmetryCovers_sound {P : List (List Nat)} {N Bm Wm c moves : Nat}
    {B W : List Nat} {syms : Array (Array Nat)}
    (hBm : Bm = mask B) (hWm : Wm = mask W)
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    (hsyms : ∀ g, g ∈ syms →
      ∃ ginv, GameSymmetry P N (fun x => g[x]!) ginv)
    (h : symmetryCovers syms N Bm Wm c moves = true) :
    ∃ g ginv, g ∈ syms ∧ GameSymmetry P N (fun x => g[x]!) ginv ∧
      CellListImage (fun x => g[x]!) B B ∧
      CellListImage (fun x => g[x]!) W W ∧ mem g[c]! moves = true := by
  subst Bm
  subst Wm
  obtain ⟨i, hi, hcover⟩ := Array.any_eq_true.mp h
  let g := syms[i]
  have hgmem : g ∈ syms := Array.getElem_mem hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hcover
  obtain ⟨ginv, hgsym⟩ := hsyms g hgmem
  exact ⟨g, ginv, hgmem, hgsym,
    cellListImage_of_permute_mask_eq hB hcover.1.1,
    cellListImage_of_permute_mask_eq hW hcover.1.2, hcover.2⟩

/-- Exact strategy-level consequence consumed by a move-node soundness proof: if `c` is a
winning first move and the Boolean cover accepts, some move recorded by the certificate is
also winning. -/
theorem symmetryCovers_whiteToMoveLoses {P : List (List Nat)} {N c moves : Nat}
    {B W : List Nat} {syms : Array (Array Nat)}
    (hB : ∀ x ∈ B, x < N) (hW : ∀ x ∈ W, x < N)
    (hsyms : ∀ g, g ∈ syms →
      ∃ ginv, GameSymmetry P N (fun x => g[x]!) ginv)
    (hcover : symmetryCovers syms N (mask B) (mask W) c moves = true)
    (hlose : Snaky.WhiteToMoveLoses P N (c :: B) W) (hcN : c < N) :
    ∃ x, mem x moves = true ∧ Snaky.WhiteToMoveLoses P N (x :: B) W := by
  obtain ⟨g, ginv, _hgmem, hgsym, hBfixed, hWfixed, hgcmem⟩ :=
    symmetryCovers_sound rfl rfl hB hW hsyms hcover
  exact ⟨g[c]!, hgcmem,
    hgsym.whiteToMoveLoses_fixed_move hlose hcN hB hW hBfixed hWfixed⟩
