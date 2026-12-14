import P13.PhysicalGuardTree

/-! A true branch-specific contract. A caller need only justify the
leaf selected by its initial prepared fields. Inactive branches can
therefore have different data preconditions. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

theorem GuardTree.correct_selected {C n : ℕ} {A : Type*} (T : GuardTree C A) (zero : Fin C)
    (jobs : A→AlignedRoutine) (cost : A→ℕ) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (post : A→(ℕ→Symbol)→Prop)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    (hJob : ∀ u, u b=marker → Rows u (b+1) ws → u (b+1+C*ws.length)=marker →
      ∃ z, AlignedRun (jobs (T.select ws)) x i (b+1) (b+1+C*ws.length) (cost (T.select ws)) u z ∧
        post (T.select ws) z) :
    ∃ z, AlignedRun (T.calls zero jobs) x i (b+1) (b+1+C*ws.length) (T.debit ws cost) t z ∧
      post (T.select ws) z := by
  induction T generalizing t with
  | leaf a => exact hJob t hl hw hr
  | node tests yes no ihY ihN =>
    apply conditional_guard_call zero tests (yes.calls zero jobs) (no.calls zero jobs) x i b t ws
      (post ((GuardTree.node tests yes no).select ws)) hl hw hr
    intro u hu hSame
    have hL : u b=marker := (hSame b (.inl le_rfl)).trans hl
    have hR : u (b+1+C*ws.length)=marker := (hSame _ (.inr (by omega))).trans hr
    by_cases hSel : tests.all (registerTest ws)=true
    · simp only [GuardTree.select,hSel,if_true,selectedRoutine] at hJob ⊢
      exact ihY u hL hu hR hJob
    · have hNo : tests.all (registerTest ws)=false := Bool.eq_false_of_not_eq_true hSel
      simp only [GuardTree.select,hNo,Bool.false_eq_true,if_false,selectedRoutine] at hJob ⊢
      exact ihN u hL hu hR hJob

end P13.Diagnostics.Indexed.PhysicalAdapter
