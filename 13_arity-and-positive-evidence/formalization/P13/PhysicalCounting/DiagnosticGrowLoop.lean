import P13.PhysicalCounting.DiagnosticGrowStep

/-! A single fixed machine repeats marked-row rounds exactly until
the original scratch counter is exhausted. The number of high
rows can therefore depend on the input without being in the code. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide

theorem grow_loop_finished {C n : ℕ} (hc : 1<C) (x : Fin n→Bool) (i : Fin (n+2))
    (b extra k fuel : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (B : FencedBank b extra ws t) (hFuel : unmarked (⟨1,hc⟩ : Fin C) ws=fuel) :
    ∃ (u : ℕ→Symbol) (orig : List (Row C)) (as : List (Fin 1)),
      orig.length=ws.length ∧ unmarked (⟨1,hc⟩ : Fin C) orig=0 ∧
      (∀ col : Fin C,col.val≠1→column col orig=column col ws) ∧
      FencedBank b (extra+fuel*k) orig u ∧
      FirstExit (growLoop C k) x (growStop C k) (bankAt (growLoop C k).initial i b t) as
        (mapConfig leftPC (mapConfig rightPC (bankAt 3 i (fencePos b orig) u))) ∧
      BoundedTrace (growLoop C k) x (fenceCap b (extra+fuel*k) orig)
        (bankAt (growLoop C k).initial i b t) as := by
  let tag : Fin C := ⟨1,hc⟩
  induction fuel generalizing ws t extra with
  | zero =>
    have hn := (first_untagged_none_iff tag ws).mpr hFuel
    obtain ⟨as,_,hE,hB⟩ := grow_iteration_stop hc x i b extra k t ws B hn
    simpa only [Nat.zero_mul,Nat.add_zero] using
      (show ∃ u orig as, orig.length=ws.length ∧ unmarked tag orig=0 ∧
          (∀ col : Fin C,col.val≠1→column col orig=column col ws) ∧ FencedBank b extra orig u ∧
          FirstExit (growLoop C k) x (growStop C k) (bankAt (growLoop C k).initial i b t) as
            (mapConfig leftPC (mapConfig rightPC (bankAt 3 i (fencePos b orig) u))) ∧
          BoundedTrace (growLoop C k) x (fenceCap b extra orig) (bankAt (growLoop C k).initial i b t) as
        from ⟨t,ws,as,rfl,hFuel,fun _ _ => rfl,B,hE,hB⟩)
  | succ fuel ih =>
    change unmarked tag ws=fuel+1 at hFuel
    have hPos : unmarked tag ws≠0 := by omega
    cases hI : firstUntagged tag ws with
    | none => exact (hPos ((first_untagged_none_iff tag ws).mp hI)).elim
    | some r =>
      obtain ⟨v,as,_,hE,hB,B'⟩ := grow_round_marked hc x i b extra k t ws B r hI
      let marked := markOne tag ws
      have hNew : unmarked tag marked=fuel := by
        have hDec := mark_spends_one tag ws r hI
        change unmarked tag marked+1=unmarked tag ws at hDec
        omega
      obtain ⟨u,orig,bs,hLen,h0,hCols,hBank,hE',hB'⟩ := ih (extra+k) v marked B' hNew
      have hf : extra+k+fuel*k=extra+(fuel+1)*k := by rw [Nat.succ_mul]; omega
      have hL : orig.length=ws.length := hLen.trans (mark_one_length tag ws)
      let u₀ : Config ((2+(4+(C+1)))+(3+((3+paddingControls C k)+3))) n :=
        mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (sweepAt 2 i b v)))
      have hAgain : atExit (growAgain C k) u₀=true := by
        simp only [u₀,growAgain,exit_right_exact]
        rfl
      have hStop : atExit (growStop C k) u₀=false := by
        simp only [u₀,growStop,outcome_right]
        rfl
      have hRestart : restartAt (growRound C k) u₀=bankAt (growLoop C k).initial i b v := rfl
      have hCap : fenceCap b (extra+k) marked≤fenceCap b (extra+k+fuel*k) orig := by
        unfold fenceCap fencePos
        rw [hLen]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.le_add_right ..)) _
      obtain ⟨hFull,hFullB⟩ := looping_iteration (growRound C k) (growAgain C k) (growStop C k) x
        (0 : Fin 1) hE (hB.mono hCap) hAgain hStop (hRestart.symm ▸ hE') (hRestart.symm ▸ hB')
      rw [hf] at hBank hFullB
      refine ⟨u,orig,as++0::bs,hL,h0,?_,hBank,hFull,hFullB⟩
      intro col hc'
      exact (hCols col hc').trans (mark_preserves_column tag col (fun he => hc' (congrArg Fin.val he)) ws)

end P13.Diagnostics.Indexed.PhysicalAdapter
