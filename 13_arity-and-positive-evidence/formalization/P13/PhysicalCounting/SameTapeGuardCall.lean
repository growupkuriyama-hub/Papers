import P13.PhysicalSelectedGuards

/-! The nondestructive guards return the identical physical tape,
not only equal numeric registers. It suffices to verify one branch
trace on the given tape, without a uniform time debit on all tapes
sharing the bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

private theorem rows_agree_inside {C : ℕ} {t u : ℕ→Symbol} {j : ℕ} {ws : List (Row C)}
    (hT : Rows t j ws) (hU : Rows u j ws) (k : ℕ) (h0 : j≤k) (h1 : k<j+C*ws.length) :
    u k=t k := by
  induction hT with
  | nil => simp at h1; omega
  | @cons j w ws hw hs ih =>
    cases hU with
    | @cons _ _ _ gW gS =>
      simp only [List.length_cons,Nat.mul_succ] at h1
      by_cases hh : k<j+C
      · let col : Fin C := ⟨k-j,by omega⟩
        have hAddr : j+col.val=k := by dsimp [col]; omega
        exact hAddr ▸ (gW col).trans (hw col).symm
      · exact ih gS (by omega) (by omega)

theorem guard_unchanged_tape {C b : ℕ} {ws : List (Row C)} {t u : ℕ→Symbol}
    (ht : Rows t (b+1) ws) (hu : Rows u (b+1) ws)
    (hFrame : ∀ k,k≤b ∨ b+C*ws.length<k → u k=t k) : u=t := by
  funext k
  by_cases h0 : k≤b
  · exact hFrame k (.inl h0)
  by_cases h1 : b+C*ws.length<k
  · exact hFrame k (.inr h1)
  · exact rows_agree_inside ht hu k (by omega) (by omega)

theorem conditional_call_same_tape {C n d : ℕ} (zero : Fin C) (plan : List (RegisterTest C))
    (A B : AlignedRoutine) (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t u : ℕ→Symbol)
    (ws : List (Row C)) (hL : t b=marker) (hRows : Rows t (b+1) ws)
    (hR : t (b+1+C*ws.length)=marker)
    (hRun : AlignedRun (selectedRoutine A B (plan.all (registerTest ws))) x i
      (b+1) (b+1+C*ws.length) d t u) :
    AlignedRun (conditionalCall zero plan A B) x i (b+1) (b+1+C*ws.length)
      (plan.length*(4*(C*ws.length)+3)+1+d) t u := by
  obtain ⟨u',hC,hu⟩ := conditional_guard_call zero plan A B x i b t ws
    (fun v => v=u) hL hRows hR (by
      intro t' hData hF
      have hId : t'=t := guard_unchanged_tape hRows hData hF
      subst t'
      exact ⟨u,hRun,rfl⟩)
  exact hu ▸ hC

theorem GuardTree.correct_one_trace {C n : ℕ} {A : Type*} (T : GuardTree C A) (zero : Fin C)
    (jobs : A→AlignedRoutine) (debit : A→ℕ) (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t u : ℕ→Symbol) (ws : List (Row C))
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker)
    (hSelected : AlignedRun (jobs (T.select ws)) x i (b+1) (b+1+C*ws.length)
      (debit (T.select ws)) t u) :
    AlignedRun (T.calls zero jobs) x i (b+1) (b+1+C*ws.length) (T.debit ws debit) t u := by
  induction T with
  | leaf a => exact hSelected
  | node plan yes no ihY ihN =>
    apply conditional_call_same_tape zero plan (yes.calls zero jobs) (no.calls zero jobs)
      x i b t u ws hL hRows hR
    cases hOk : plan.all (registerTest ws)
    · simp only [hOk,selectedRoutine,GuardTree.select,Bool.false_eq_true,if_false] at hSelected ⊢
      exact ihN hSelected
    · simp only [hOk,selectedRoutine,GuardTree.select,if_true] at hSelected ⊢
      exact ihY hSelected

end P13.Diagnostics.Indexed.PhysicalAdapter
