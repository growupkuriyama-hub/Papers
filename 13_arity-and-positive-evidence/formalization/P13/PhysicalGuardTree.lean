import P13.PhysicalConditionalCall

/-! Compile a finite guard tree into real fixed control. Different
leaf jobs can use different machines, costs and tape postconditions.
Only the selected leaf runs, and every guard before it is physically
evaluated on the same nondestructively preserved bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

inductive GuardTree (C : ℕ) (A : Type*)
  | leaf (a : A)
  | node (tests : List (RegisterTest C)) (yes no : GuardTree C A)

def GuardTree.select {C : ℕ} {A : Type*} (ws : List (Row C)) : GuardTree C A→A
  | .leaf a => a
  | .node tests yes no => if tests.all (registerTest ws) then yes.select ws else no.select ws

def GuardTree.calls {C : ℕ} {A : Type*} (zero : Fin C) (jobs : A→AlignedRoutine) :
    GuardTree C A→AlignedRoutine
  | .leaf a => jobs a
  | .node tests yes no => conditionalCall zero tests (yes.calls zero jobs) (no.calls zero jobs)

def GuardTree.debit {C : ℕ} {A : Type*} (ws : List (Row C)) (jobs : A→ℕ) :
    GuardTree C A→ℕ
  | .leaf a => jobs a
  | .node tests yes no => tests.length*(4*(C*ws.length)+3)+1+
    (if tests.all (registerTest ws) then yes.debit ws jobs else no.debit ws jobs)

theorem GuardTree.correct {C n : ℕ} {A : Type*} (T : GuardTree C A) (zero : Fin C)
    (jobs : A→AlignedRoutine) (cost : A→ℕ) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (post : A→(ℕ→Symbol)→Prop)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    (hJob : ∀ a u, u b=marker → Rows u (b+1) ws → u (b+1+C*ws.length)=marker →
      ∃ z, AlignedRun (jobs a) x i (b+1) (b+1+C*ws.length) (cost a) u z ∧ post a z) :
    ∃ z, AlignedRun (T.calls zero jobs) x i (b+1) (b+1+C*ws.length) (T.debit ws cost) t z ∧
      post (T.select ws) z := by
  induction T generalizing t with
  | leaf a => exact hJob a t hl hw hr
  | node tests yes no ihY ihN =>
    apply conditional_guard_call zero tests (yes.calls zero jobs) (no.calls zero jobs) x i b t ws
      (post ((GuardTree.node tests yes no).select ws)) hl hw hr
    intro u hu hSame
    have hL : u b=marker := (hSame b (.inl le_rfl)).trans hl
    have hR : u (b+1+C*ws.length)=marker := (hSame _ (.inr (by omega))).trans hr
    by_cases hSel : tests.all (registerTest ws)=true
    · simp only [hSel,if_true,selectedRoutine,GuardTree.select]
      exact ihY u hL hu hR
    · have hNo : tests.all (registerTest ws)=false := by
        cases h : tests.all (registerTest ws) <;> simp_all
      simp only [hNo,Bool.false_eq_true,if_false,selectedRoutine,GuardTree.select]
      exact ihN u hL hu hR

end P13.Diagnostics.Indexed.PhysicalAdapter
