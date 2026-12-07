import PositionalGames.Qubic.Game

/-!
# Symmetry: `XWins` is invariant under line-preserving cell permutations

If `f` and `g` are mutually inverse maps of cells, each sending every line onto a set containing a
line, then relabelling a position by `f` preserves `XWins` and `OLoses`.
-/
namespace PositionalGames.Qubic

/-- Relabel a position: the cell `c` of `p.comap f` holds what cell `f c` holds in `p`. -/
def Pos.comap (p : Pos) (f : Cell → Cell) : Pos := ⟨fun c => p.X (f c), fun c => p.O (f c)⟩

/-- `f` maps every line onto a set of cells containing a line. -/
def MapsLines (f : Cell → Cell) : Prop := ∀ L ∈ lines, ∃ L' ∈ lines, ∀ c ∈ L', ∃ y ∈ L, f y = c

section
variable {f g : Cell → Cell}

theorem hasLine_comp (hfg : ∀ c, f (g c) = c) (hg : MapsLines g) {S : Cell → Bool}
    (h : HasLine S) : HasLine (fun c => S (f c)) := by
  obtain ⟨L, hL, hS⟩ := h
  obtain ⟨L', hL', hsub⟩ := hg L hL
  refine ⟨L', hL', fun c hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hsub c hc
  simp only [hfg]
  exact hS y hy

theorem hasLine_of_comp (hf : MapsLines f) {S : Cell → Bool} (h : HasLine (fun c => S (f c))) :
    HasLine S := by
  obtain ⟨L, hL, hS⟩ := h
  obtain ⟨L', hL', hsub⟩ := hf L hL
  refine ⟨L', hL', fun c hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hsub c hc
  exact hS y hy

theorem add_comp (hfg : ∀ c, f (g c) = c) (hgf : ∀ c, g (f c) = c) (S : Cell → Bool) (m : Cell) :
    add (fun c => S (f c)) (g m) = fun c => add S m (f c) := by
  funext c
  simp only [add]
  congr 1
  apply decide_eq_decide.2
  constructor
  · rintro rfl; exact hfg m
  · intro h; rw [← h, hgf]

theorem comap_playX (hfg : ∀ c, f (g c) = c) (hgf : ∀ c, g (f c) = c) (p : Pos) (m : Cell) :
    (p.comap f).playX (g m) = (p.playX m).comap f := by
  simp only [Pos.comap, Pos.playX, add_comp hfg hgf]

theorem comap_playO (hfg : ∀ c, f (g c) = c) (hgf : ∀ c, g (f c) = c) (p : Pos) (c : Cell) :
    (p.comap f).playO c = (p.playO (f c)).comap f := by
  have := add_comp hfg hgf p.O (f c)
  rw [hgf] at this
  simp only [Pos.comap, Pos.playO, this]

theorem comap_empty (p : Pos) (c : Cell) : (p.comap f).Empty c ↔ p.Empty (f c) := Iff.rfl

theorem comap_comap (hgf : ∀ c, g (f c) = c) (p : Pos) : (p.comap g).comap f = p := by
  simp [Pos.comap, hgf]

/-- **Symmetry.** -/
theorem XWins.comap (hfg : ∀ c, f (g c) = c) (hgf : ∀ c, g (f c) = c) (hf : MapsLines f)
    (hg : MapsLines g) {p : Pos} (h : XWins p) : XWins (p.comap f) := by
  induction h with
  | win p m hm hl =>
    refine XWins.win _ (g m) ?_ ?_
    · show p.Empty (f (g m)); rw [hfg]; exact hm
    · rw [comap_playX hfg hgf]
      exact hasLine_comp hfg hg hl
  | move p m hm hfree hsafe hwin ih =>
    refine XWins.move _ (g m) ?_ ?_ ?_ ?_
    · show p.Empty (f (g m)); rw [hfg]; exact hm
    · obtain ⟨c, hc⟩ := hfree
      refine ⟨g c, ?_⟩
      rw [comap_playX hfg hgf, comap_empty, hfg]
      exact hc
    · intro c hc hl
      rw [comap_playX hfg hgf] at hc hl
      rw [comap_playO hfg hgf] at hl
      exact hsafe (f c) hc (hasLine_of_comp hf hl)
    · intro c hc
      rw [comap_playX hfg hgf] at hc ⊢
      rw [comap_playO hfg hgf]
      exact ih (f c) hc

theorem OLoses.comap (hfg : ∀ c, f (g c) = c) (hgf : ∀ c, g (f c) = c) (hf : MapsLines f)
    (hg : MapsLines g) {p : Pos} (h : OLoses p) : OLoses (p.comap f) := by
  obtain ⟨⟨c, hc⟩, hsafe, hwin⟩ := h
  refine ⟨⟨g c, ?_⟩, fun c hc hl => ?_, fun c hc => ?_⟩
  · show p.Empty (f (g c)); rw [hfg]; exact hc
  · rw [comap_playO hfg hgf] at hl
    exact hsafe (f c) hc (hasLine_of_comp hf hl)
  · rw [comap_playO hfg hgf]
    exact XWins.comap hfg hgf hf hg (hwin (f c) hc)

end

end PositionalGames.Qubic
