import PositionalGames.Qubic.Sound

/-!
# From certified children to openings

* `oLoses_of_cover`: X has opened on `x0`; if every O reply maps, by a checked symmetry fixing
  `x0`, onto one of the listed replies `reps`, and X wins after each listed reply, then O (to move)
  loses.
* `oLoses_any`: if every cell maps by a checked symmetry onto cell 0 or cell 1, then X wins after
  opening anywhere, given wins after opening on 0 and on 1.

The covering facts are Boolean checks (`coverOK`, `orbitOK`), evaluated once.
-/
namespace PositionalGames.Qubic

theorem toPos_bits (a c : Cell) : toPos (bit a) (bit c) = (start.playX a).playO c := by
  simp only [toPos, start, Pos.playX, Pos.playO]
  congr <;> funext d <;> simp [add]

theorem toPos_bit_zero (a : Cell) : toPos (bit a) 0 = start.playX a := by
  simp only [toPos, start, Pos.playX]
  congr <;> funext d <;> simp [add]

/-- No line lies inside a single cell. -/
theorem no_line_single (c : Cell) : ¬ HasLine (add (fun _ => false) c) := by
  have key : ∀ c : Cell, ∀ L ∈ lines, ∃ a ∈ L, a ≠ c := by decide +kernel
  rintro ⟨L, hL, h⟩
  obtain ⟨a, ha, hne⟩ := key c L hL
  have := h a ha
  simp [add, hne] at this

theorem apSlow_zero {p : Perm} (hp : permOK p = true) : apSlow p 0 = 0 :=
  bb_ext fun d => by rw [has_apSlow hp]; simp

/-- `OLoses` is invariant under a checked symmetry. -/
theorem OLoses.of_apSlow {p : Perm} (hp : permOK p = true) {x o : BB}
    (h : OLoses (toPos (apSlow p x) (apSlow p o))) : OLoses (toPos x o) := by
  obtain ⟨hqp, hpq, hP, hQ⟩ := permOK_sound hp
  rw [toPos_apSlow hp] at h
  have := OLoses.comap hpq hqp hP hQ h
  rwa [comap_comap hqp] at this

/-- Every O reply to X's opening on `x0` maps, by an element of `G` fixing `x0`, onto a cell of
`reps`. -/
def coverOK (G : Array Perm) (x0 : Cell) (reps : List Cell) : Bool :=
  allCells.all fun c => c == x0 || G.any fun p =>
    apSlow p (bit x0) == bit x0 && reps.any fun k => apSlow p (bit c) == bit k

theorem oLoses_of_cover {G : Array Perm} (hg : G.all permOK = true) {x0 : Cell}
    {reps : List Cell} (hc : coverOK G x0 reps = true)
    (h : ∀ k ∈ reps, XWins ((start.playX x0).playO k)) : OLoses (start.playX x0) := by
  have hg' : ∀ p ∈ G, permOK p = true := fun p hp => Array.all_eq_true_iff_forall_mem.1 hg p hp
  refine ⟨⟨if x0 = 0 then 1 else 0, ?_⟩, fun c _ => no_line_single c, fun c hc' => ?_⟩
  · by_cases h0 : x0 = 0
    · subst h0; simp only [Pos.Empty, start, Pos.playX, add]; decide
    · simp only [Pos.Empty, start, Pos.playX, add, h0, ite_false]
      exact ⟨by simp [Ne.symm h0], trivial⟩
  · have hne : c ≠ x0 := by
      intro e; subst e
      have := hc'.1
      simp [start, Pos.playX, add] at this
    unfold coverOK at hc
    rw [List.all_eq_true] at hc
    have := hc c (mem_allCells c)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Array.any_eq_true',
      Bool.and_eq_true, List.any_eq_true] at this
    obtain ⟨p, hp, hfix, k, hk, himg⟩ := this
    have hw := h k hk
    rw [← toPos_bits, ← hfix, ← himg] at hw
    rw [← toPos_bits]
    exact XWins.of_apSlow (hg' p hp) hw

/-- Every cell maps, by an element of `G`, onto a cell of `targets`. -/
def orbitOK (G : Array Perm) (targets : List Cell) : Bool :=
  allCells.all fun c => G.any fun p => targets.any fun k => apSlow p (bit c) == bit k

theorem oLoses_any {G : Array Perm} (hg : G.all permOK = true) {targets : List Cell}
    (ho : orbitOK G targets = true) (h : ∀ k ∈ targets, OLoses (start.playX k)) :
    ∀ c, OLoses (start.playX c) := by
  have hg' : ∀ p ∈ G, permOK p = true := fun p hp => Array.all_eq_true_iff_forall_mem.1 hg p hp
  intro c
  unfold orbitOK at ho
  rw [List.all_eq_true] at ho
  have := ho c (mem_allCells c)
  simp only [Array.any_eq_true', List.any_eq_true, beq_iff_eq] at this
  obtain ⟨p, hp, k, hk, himg⟩ := this
  have hw := h k hk
  rw [← toPos_bit_zero, ← himg, ← apSlow_zero (hg' p hp)] at hw
  rw [← toPos_bit_zero]
  exact OLoses.of_apSlow (hg' p hp) hw

end PositionalGames.Qubic
