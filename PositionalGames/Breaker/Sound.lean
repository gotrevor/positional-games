import PositionalGames.Breaker.Paving
import PositionalGames.Breaker.Moves

/-!
# Soundness of the Breaker checker

`checkCert_sound`: if the compiled checker accepts a certificate for an `R × C` board from
the empty position, Black (moving first) has no winning strategy in the sense of
`Snaky.BlackWins`.  This is the one theorem the 8 × 9 and 9 × 9 results rest on, together
with `native_decide`'s evaluation of the checker.  See `docs/DIRECTION-breaker-checker.md`.
-/
namespace PositionalGames.Breaker

/-- Fuel induction for the compiled checker.  Besides refuting `BlackWins`, the induction
keeps the checker's initial "Black has not already won" guard; the latter is what makes
null White replies (passes) sound even at positions with no remaining free cell. -/
theorem checkNode_safe {P : List (List Nat)} (ctx : Ctx)
    (hpl : ctx.pl = (P.map mask).toArray)
    (hP : ∀ p ∈ P, ∀ x ∈ p, x < ctx.N)
    (hsyms : ∀ g, g ∈ ctx.syms →
      ∃ ginv, GameSymmetry P ctx.N (fun x => g[x]!) ginv) :
    ∀ fuel i B W,
      (∀ x ∈ B, x < ctx.N) →
      (∀ x ∈ W, x < ctx.N) →
      (∀ x ∈ B, x ∉ W) →
      checkNode ctx fuel i (mask B) (mask W) = true →
      PositionSafe P ctx.N B W := by
  intro fuel
  induction fuel with
  | zero =>
      intro i B W hB hW hBW hcheck
      simp [checkNode] at hcheck
  | succ fuel ih =>
      intro i B W hB hW hBW hcheck
      simp only [checkNode] at hcheck
      rw [hpl] at hcheck
      split at hcheck
      · simp at hcheck
      · rename_i hguard
        have hnotWon : NoBlackPlacement P B :=
          noBlackPlacement_of_guard hBW (Bool.eq_false_of_ne_true hguard)
        refine ⟨hnotWon, ?_⟩
        split at hcheck
        · exact checkPaving_sound hB hW hBW hcheck
        · let entries := readMoveEntries ctx.b
              ctx.offs[i]! (rd ctx.b (ctx.offs[i]! + 1) 2)
          have hchildren : ∀ e ∈ entries,
              PositionSafe P ctx.N (e.black :: B)
                (if e.white = 91 then W else e.white :: W) := by
            intro e he
            have hvalid :=
              moveEntriesValidAux_entry (checkMoveEntries_valid hcheck) he
            have hbFree := (mem_free_eq_true_iff hB hW).1 hvalid.1
            have hB' : ∀ x ∈ e.black :: B, x < ctx.N := by
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hbFree.1
              · exact hB x hx
            have hchild := checkMoveEntries_child hcheck he
            by_cases hpass : e.white = 91
            · have hBW' : ∀ x ∈ e.black :: B, x ∉ W := by
                intro x hx
                rcases List.mem_cons.1 hx with rfl | hx
                · exact hbFree.2.2
                · exact hBW x hx
              have hsafe := ih e.child (e.black :: B) W hB' hW hBW' (by
                simpa [mask_cons, hpass] using hchild)
              simpa [hpass] using hsafe
            · rcases hvalid.2 with hpass' | hwhite
              · exact False.elim (hpass hpass')
              · have hwFree := (mem_free_eq_true_iff hB hW).1 hwhite.1
                have hW' : ∀ x ∈ e.white :: W, x < ctx.N := by
                  intro x hx
                  rcases List.mem_cons.1 hx with rfl | hx
                  · exact hwFree.1
                  · exact hW x hx
                have hBW' : ∀ x ∈ e.black :: B, x ∉ e.white :: W := by
                  intro x hxB hxW
                  rcases List.mem_cons.1 hxB with rfl | hxB
                  · rcases List.mem_cons.1 hxW with hx | hxW
                    · exact hwhite.2 hx.symm
                    · exact hbFree.2.2 hxW
                  · rcases List.mem_cons.1 hxW with hx | hxW
                    · exact hwFree.2.1 (hx ▸ hxB)
                    · exact hBW x hxB hxW
                have hsafe := ih e.child (e.black :: B) (e.white :: W)
                  hB' hW' hBW' (by simpa [mask_cons, hpass] using hchild)
                simpa [hpass] using hsafe
          exact checkMoveEntries_sound hB hW hBW hP hsyms hnotWon hcheck hchildren

theorem checkCert_sound {R C root : Nat} {data : String}
    (h : checkCert R C root [] [] data = true) :
    ¬ Snaky.BlackWins (Snaky.placements R C Snaky.snaky) (R * C) [] [] := by
  simp only [checkCert, Bool.and_eq_true] at h
  let P := Snaky.placements R C Snaky.snaky
  let ctx : Ctx :=
    { b := data.toUTF8, offs := nodeOffsets data.toUTF8, N := R * C,
      pl := (P.map mask).toArray, syms := symmetries R C }
  have hP : ∀ p ∈ P, ∀ x ∈ p, x < ctx.N := by
    simpa [P, ctx] using placementsBounded_sound h.1.1
  have hsyms : ∀ g, g ∈ ctx.syms →
      ∃ ginv, GameSymmetry P ctx.N (fun x => g[x]!) ginv := by
    simpa [P, ctx] using symmetriesValid_sound hP h.1.2
  have hnode : checkNode ctx 200 root (mask []) (mask []) = true := by
    simpa [P, ctx] using h.2
  have hsafe := checkNode_safe ctx (P := P) rfl hP hsyms 200 root [] []
    (by simp) (by simp) (by simp) hnode
  simpa [P, ctx, PositionSafe] using hsafe.2

end PositionalGames.Breaker
