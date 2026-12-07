import PositionalGames.Qubic.Check
import PositionalGames.Qubic.Symmetry

/-!
# Soundness of the checker

`checkCert_sound`: if every element of `group` passes `permOK` (`group_ok`, checked once) and
`checkCert txt x0 o0 = true`, then `XWins (toPos x0 o0)`.

* `vcfOK_sound`: a verified VCF line wins.
* `toPos_apSlow`, `XWins.of_apSlow`: a checked symmetry maps winning positions to winning
  positions.
* `localOK_sound`: induction on the (checked) measure over the closure `K`.
-/
namespace PositionalGames.Qubic

/-! ## Lines -/

theorem hasLine_iff (b : BB) : hasLine b = true ↔ HasLine (has b) := by
  unfold hasLine HasLine lineTab
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hl
    refine ⟨L, hL, fun c hc => ?_⟩
    have := congrArg (has · c) (eq_of_beq he)
    simp only [mkLine, has_and, has_maskOf, hc, decide_true, Bool.and_true] at this
    exact this
  · rintro ⟨L, hL, hall⟩
    refine ⟨mkLine L, List.mem_map_of_mem hL, ?_⟩
    simp only [mkLine, beq_iff_eq]
    apply bb_ext
    intro c
    simp only [has_and, has_maskOf]
    by_cases hc : c ∈ L <;> simp [hc, hall c]

theorem has_lineThreat (L : List Cell) (b : BB) (c : Cell) :
    has (lineThreat (mkLine L) b) c = true ↔
      c ∈ L ∧ has b c = false ∧ ∀ y ∈ L, y ≠ c → has b y = true := by
  unfold lineThreat mkLine
  simp only
  split
  · rename_i h
    rw [List.any_eq_true] at h
    obtain ⟨_, hm, he⟩ := h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    have hr : maskOf L &&& ~~~b = bit d := (eq_of_beq he).symm
    have key : ∀ y, (decide (y ∈ L) && !has b y) = decide (y = d) := fun y => by
      have := congrArg (has · y) hr
      simpa using this
    rw [hr, has_bit]
    constructor
    · intro hcd
      simp only [decide_eq_true_eq] at hcd
      subst hcd
      have k := key c
      simp only [decide_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k
      refine ⟨k.1, k.2, fun y hy hne => ?_⟩
      have k2 := key y
      simp only [hy, decide_true, Bool.true_and, hne, decide_false, Bool.not_eq_false'] at k2
      exact k2
    · rintro ⟨hc, hb, -⟩
      have k := key c
      simp only [hc, decide_true, hb, Bool.not_false, Bool.and_self] at k
      simp only [decide_eq_true_eq]
      exact of_decide_eq_true k.symm
  · rename_i h
    simp only [has_zero, Bool.false_eq_true, false_iff, not_and]
    intro hc hb hy
    apply h
    rw [List.any_eq_true]
    refine ⟨bit c, List.mem_map_of_mem hc, ?_⟩
    simp only [beq_iff_eq]
    apply bb_ext
    intro y
    simp only [has_bit, has_and, has_maskOf, has_not]
    by_cases hyc : y = c
    · subst hyc; simp [hc, hb]
    · by_cases hyL : y ∈ L
      · simp [hyc, hyL, hy y hyL hyc]
      · simp [hyc, hyL]

theorem has_threatsRaw (b : BB) (c : Cell) : has (threatsRaw b) c = true ↔
    has b c = false ∧ ∃ L ∈ lines, c ∈ L ∧ ∀ y ∈ L, y ≠ c → has b y = true := by
  unfold threatsRaw
  rw [has_foldl_or]
  simp only [has_zero, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2, h3⟩ := (has_lineThreat L b c).1 h
    exact ⟨h2, L, hL, h1, h3⟩
  · rintro ⟨h2, L, hL, h1, h3⟩
    exact ⟨mkLine L, List.mem_map_of_mem hL, (has_lineThreat L b c).2 ⟨h1, h2, h3⟩⟩

/-- A threat cell completes a line. -/
theorem hasLine_add_of_threat {b : BB} {t : Cell} (h : has (threatsRaw b) t = true) :
    HasLine (add (has b) t) := by
  obtain ⟨_, L, hL, -, hy⟩ := (has_threatsRaw b t).1 h
  refine ⟨L, hL, fun y hyL => ?_⟩
  by_cases e : y = t
  · simp [add, e]
  · simp [add, e, hy y hyL e]

/-- A cell completing a line (for an owner with no line yet) is a threat cell. -/
theorem threat_of_hasLine_add {d : BB} {c : Cell} (hnl : ¬ HasLine (has d))
    (hc : has d c = false) (h : HasLine (add (has d) c)) : has (threatsRaw d) c = true := by
  obtain ⟨L, hL, hall⟩ := h
  rw [has_threatsRaw]
  refine ⟨hc, L, hL, ?_, fun y hy hne => ?_⟩
  · apply Classical.byContradiction
    intro hcL
    apply hnl
    refine ⟨L, hL, fun y hy => ?_⟩
    have := hall y hy
    simp only [add, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with rfl | h
    · exact absurd hy hcL
    · exact h
  · have := hall y hy
    simpa [add, hne] using this

/-! ## Moves on bitboards -/

theorem has_empty (x o : BB) (c : Cell) : has (~~~(x ||| o)) c = true ↔ (toPos x o).Empty c := by
  simp [toPos, Pos.Empty]

theorem empty_after (x o : BB) (m c : Cell) :
    has (~~~(x ||| o) &&& ~~~bit m) c = has (~~~((x ||| bit m) ||| o)) c := by
  simp only [has_and, has_not, has_or, has_bit]
  cases has x c <;> cases has o c <;> simp

theorem pick_some {b : BB} {k : Cell} (h : pick b = some k) : has b k = true := by
  unfold pick at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h

theorem ne_zero_of_bne {b : BB} (h : (b != 0) = true) : b ≠ 0 := by
  simpa using h

/-- X completes a line now. -/
theorem xwins_of_threat {x o : BB} {t : Cell}
    (ht : has (threatsRaw x &&& ~~~(x ||| o)) t = true) : XWins (toPos x o) := by
  simp only [has_and, Bool.and_eq_true] at ht
  refine XWins.win _ t ((has_empty x o t).1 ht.2) ?_
  exact hasLine_add_of_threat ht.1

/-- X's move `m` followed by O's reply `c`: an X threat `t ≠ c` wins. -/
theorem xwins_child_of_threat {x o : BB} {m c t : Cell}
    (ht : has (threatsRaw (x ||| bit m) &&& (~~~(x ||| o) &&& ~~~bit m)) t = true) (htc : t ≠ c) :
    XWins (toPos (x ||| bit m) (o ||| bit c)) := by
  apply xwins_of_threat (t := t)
  simp only [has_and, Bool.and_eq_true] at ht ⊢
  refine ⟨ht.1, ?_⟩
  have h2 := ht.2.1
  have h3 := ht.2.2
  simp only [has_not, has_or, has_bit] at h2 h3 ⊢
  cases hx : has x t <;> cases ho : has o t <;> simp_all

/-- X moves to `m`; O, to move, has a free cell, no line-completing reply, and loses after every
reply. -/
theorem xwins_of_move {x o : BB} {m : Cell} (hm : has (~~~(x ||| o)) m = true)
    (hfree : ∃ c, has (~~~(x ||| o) &&& ~~~bit m) c = true)
    (hsafe : ∀ c, has (~~~(x ||| o) &&& ~~~bit m) c = true → ¬ HasLine (add (has o) c))
    (hwin : ∀ c, has (~~~(x ||| o) &&& ~~~bit m) c = true →
      XWins (toPos (x ||| bit m) (o ||| bit c))) :
    XWins (toPos x o) := by
  refine XWins.move _ m ((has_empty x o m).1 hm) ?_ ?_ ?_
  · obtain ⟨c, hc⟩ := hfree
    refine ⟨c, ?_⟩
    rw [← toPos_playX, ← has_empty, ← empty_after]
    exact hc
  · intro c hc
    rw [← toPos_playX, ← has_empty, ← empty_after] at hc
    exact hsafe c hc
  · intro c hc
    rw [← toPos_playX, ← has_empty, ← empty_after] at hc
    rw [← toPos_playX, ← toPos_playO]
    exact hwin c hc

/-! ## VCF -/

theorem vcfOK_sound : ∀ (w : List Cell) (a d : BB), vcfOK w a d = true → ¬ HasLine (has d) →
    XWins (toPos a d)
  | [], a, d, h, _ => by
    simp only [vcfOK] at h
    obtain ⟨t, ht⟩ := exists_has_of_ne (ne_zero_of_bne h)
    exact xwins_of_threat ht
  | m :: w, a, d, h, hnl => by
    simp only [vcfOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, hD⟩, hrest⟩ := h
    split at hrest
    · cases hrest
    · rename_i t hpick
      have ht := pick_some hpick
      -- no defender reply completes a line
      have hsafe : ∀ c, has (~~~(a ||| d) &&& ~~~bit m) c = true → ¬ HasLine (add (has d) c) := by
        intro c hc hl
        have hc' := hc
        simp only [has_and, has_not, has_or, has_bit, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc'
        have hthr := threat_of_hasLine_add hnl hc'.1.2 hl
        have : has (threatsRaw d &&& ~~~(a ||| d) &&& ~~~bit m) c = true := by
          simp only [has_and, hthr, Bool.true_and]
          simpa [has_and] using hc
        rw [hD, has_zero] at this
        cases this
      have htT := ht
      rw [has_and, Bool.and_eq_true] at htT
      refine xwins_of_move hm ⟨t, htT.2⟩ hsafe fun c hc => ?_
      by_cases htc : t = c
      · subst htc
        simp only [Bool.or_eq_true] at hrest
        rcases hrest with h2 | hv
        · obtain ⟨t2, ht2⟩ := exists_has_of_ne (ne_zero_of_bne h2)
          simp only [has_and, has_not, has_bit, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at ht2
          exact xwins_child_of_threat (by simpa [has_and] using ht2.1) ht2.2
        · refine vcfOK_sound w _ _ hv ?_
          rw [has_add]
          exact hsafe t hc
      · exact xwins_child_of_threat ht htc

/-! ## Symmetries -/

theorem mapsLines_sound {f : Cell → Cell} (h : mapsLines f = true) : MapsLines f := by
  intro L hL
  unfold mapsLines at h
  rw [List.all_eq_true] at h
  have := h L hL
  rw [List.any_eq_true] at this
  obtain ⟨L', hL', hall⟩ := this
  refine ⟨L', hL', fun c hc => ?_⟩
  rw [List.all_eq_true] at hall
  have := hall c hc
  rw [List.contains_iff_mem, List.mem_map] at this
  exact this

theorem permOK_sound {p : Perm} (h : permOK p = true) :
    (∀ c, p.inv.app (p.app c) = c) ∧ (∀ c, p.app (p.inv.app c) = c) ∧
      MapsLines p.app ∧ MapsLines p.inv.app := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hinv, hp⟩, hq⟩ := h
  exact ⟨fun c => (hinv c (mem_allCells c)).1, fun c => (hinv c (mem_allCells c)).2,
    mapsLines_sound hp, mapsLines_sound hq⟩

theorem has_apSlow {p : Perm} (hp : permOK p = true) (b : BB) (d : Cell) :
    has (apSlow p b) d = has b (p.inv.app d) := by
  obtain ⟨hqp, hpq, -, -⟩ := permOK_sound hp
  unfold apSlow
  apply Bool.eq_iff_iff.2
  rw [has_foldl_or]
  simp only [has_zero, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨c, -, hc⟩
    split at hc
    · rename_i hb
      rw [has_bit] at hc
      simp only [decide_eq_true_eq] at hc
      subst hc
      rw [hqp]; exact hb
    · simp at hc
  · intro hb
    refine ⟨p.inv.app d, mem_allCells _, ?_⟩
    simp [hb, hpq]

theorem toPos_apSlow {p : Perm} (hp : permOK p = true) (x o : BB) :
    toPos (apSlow p x) (apSlow p o) = (toPos x o).comap p.inv.app := by
  have hX : has (apSlow p x) = fun c => has x (p.inv.app c) := funext (has_apSlow hp x)
  have hO : has (apSlow p o) = fun c => has o (p.inv.app c) := funext (has_apSlow hp o)
  show Pos.mk (has (apSlow p x)) (has (apSlow p o)) =
    Pos.mk (fun c => has x (p.inv.app c)) (fun c => has o (p.inv.app c))
  rw [hX, hO]

/-- A position whose image under a checked symmetry is won is won. -/
theorem XWins.of_apSlow {p : Perm} (hp : permOK p = true) {x o : BB}
    (h : XWins (toPos (apSlow p x) (apSlow p o))) : XWins (toPos x o) := by
  obtain ⟨hqp, hpq, hP, hQ⟩ := permOK_sound hp
  rw [toPos_apSlow hp] at h
  have := XWins.comap hpq hqp hP hQ h
  rwa [comap_comap hqp] at this

/-! ## The closure -/

theorem inKAt_spec {cx : Ctx} {n g : Nat} {x o : BB} (h : inKAt cx n g x o = true) :
    ∃ p ∈ cx.G, ∃ hint, ((apSlow p x, apSlow p o), hint) ∈ cx.K ∧
      measure (apSlow p x) (apSlow p o) < n := by
  unfold inKAt at h
  cases hq : cx.G[g]? with
  | none => rw [hq] at h; simp at h
  | some p =>
    rw [hq] at h
    dsimp only at h
    cases hi : cx.idx.get? (apSlow p x, apSlow p o) with
    | none => rw [hi] at h; simp at h
    | some i =>
      rw [hi] at h
      dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨he, hlt⟩ := h
      rw [Option.map_eq_some_iff] at he
      obtain ⟨⟨k, hint⟩, hk, rfl⟩ := he
      exact ⟨p, Array.mem_of_getElem? hq, hint, Array.mem_of_getElem? hk, hlt⟩

theorem inK_spec {cx : Ctx} {n : Nat} {x o : BB} (h : inK cx n x o = true) :
    ∃ p ∈ cx.G, ∃ hint, ((apSlow p x, apSlow p o), hint) ∈ cx.K ∧
      measure (apSlow p x) (apSlow p o) < n :=
  inKAt_spec h

theorem localOK_sound {cx : Ctx} (hg : ∀ p ∈ cx.G, permOK p = true)
    (hK : ∀ k ∈ cx.K, localOK cx k.1.1 k.1.2 k.2 = true) :
    ∀ n x o hint, ((x, o), hint) ∈ cx.K → measure x o < n → XWins (toPos x o) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro x o hint hmem hlt
    have h := hK _ hmem
    simp only [localOK, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hnlb, h⟩ := h
    have hnl : ¬ HasLine (has o) := fun hl => by
      rw [← hasLine_iff] at hl; rw [hl] at hnlb; cases hnlb
    cases hint with
    | vcf w => exact vcfOK_sound w x o h hnl
    | move m =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hm, hfree⟩, hO⟩, hall⟩ := h
      refine xwins_of_move hm (exists_has_of_ne (ne_zero_of_bne hfree)) ?_ ?_
      · intro c hc hl
        have hc' := hc
        simp only [has_and, has_not, has_or, has_bit, Bool.and_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc'
        have hthr := threat_of_hasLine_add hnl hc'.1.2 hl
        have : has (threatsRaw o &&& (~~~(x ||| o) &&& ~~~bit m)) c = true := by
          simp only [has_and, hthr, Bool.true_and]
          simpa [has_and] using hc
        rw [hO, has_zero] at this
        cases this
      · intro c hc
        rcases hall c (mem_allCells c) with (hne | hthr) | hin
        · rw [hc] at hne; cases hne
        · obtain ⟨t, ht⟩ := exists_has_of_ne (ne_zero_of_bne hthr)
          simp only [has_and, has_not, has_bit, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at ht
          exact xwins_child_of_threat (by simpa [has_and] using ht.1) ht.2
        · obtain ⟨p, hp, hint', hk, hlt'⟩ := inK_spec hin
          exact XWins.of_apSlow (hg p hp) (ih _ _ hint' hk (by omega))

theorem checkWith_sound {G : Array Perm} {tabs : Array UInt64} (hg : G.all permOK = true)
    {txt : String} {x0 o0 : BB} (h : checkWith G tabs txt x0 o0 = true) : XWins (toPos x0 o0) := by
  have hg' : ∀ p ∈ G, permOK p = true := fun p hp => Array.all_eq_true_iff_forall_mem.1 hg p hp
  unfold checkWith at h
  cases hK : explore tabs (parseDict txt) x0 o0 with
  | none => rw [hK] at h; simp at h
  | some K =>
    rw [hK] at h
    dsimp only at h
    simp only [Ctx.ok, Bool.and_eq_true] at h
    obtain ⟨hall, hroot⟩ := h
    have hK : ∀ k ∈ (mkCtx G tabs K).K, localOK (mkCtx G tabs K) k.1.1 k.1.2 k.2 = true :=
      fun k hk => Array.all_eq_true_iff_forall_mem.1 hall k hk
    obtain ⟨p, hp, hint, hk, hlt⟩ := inK_spec hroot
    exact XWins.of_apSlow (hg' p hp) (localOK_sound hg' hK 65 _ _ hint hk hlt)

/-- **Soundness of the checker.** -/
theorem checkCert_sound (hg : group.all permOK = true) {txt : String} {x0 o0 : BB}
    (h : checkCert txt x0 o0 = true) : XWins (toPos x0 o0) :=
  checkWith_sound hg h

end PositionalGames.Qubic
