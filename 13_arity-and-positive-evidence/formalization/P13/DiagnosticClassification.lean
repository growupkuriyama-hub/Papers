import P13.DiagnosticSupport.TransitionLinearDecision
import P13.DiagnosticSupport.TransitionTwoWayReductions
import P13.DiagnosticSupport.CayleyTableDecision
import P13.IndependentCompletionClassification

/-! Paper 13's diagnostic criteria on the actual observation typing.
Only the finite graph and table algorithms are migrated; the
general logspace-model theorem NL=coNL is not a premise we prove here. -/
namespace P13.Diagnostics
open P11.FixedTyping P11.FixedTyping.Cayley P13.Observation P13.Completion

variable {A S : Type*} [Semigroup S]

theorem table_failure_short [Fintype S] (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hBad : ¬RestrictedFibreCondition Set.univ s) :
    ∃ (e : S) (x y : PosWord A), e*e=e ∧ e∉K.carrier ∧ s x=e ∧ s y=e ∧
      x.val.length≤2*Fintype.card S ∧ y.val.length≤2*Fintype.card S ∧
      x.val*y.val≠y.val*x.val :=
  short_failure_certificate K s onto (fun he => hBad ((all_tests_iff_paper11 K s).mpr he))

variable [DecidableEq A] [DecidableEq S]

theorem multiplication_table_test [Fintype S] (K : MinimalIdeal S)
    (f : A→S) (fallback : S) (onto : Function.Surjective (typingOfLetters f fallback))
    (nodes : List S) (L : List A) (hN : nodes.Nodup)
    (hS : ∀ v : S, v∈nodes) (hA : ∀ a : A, a∈L) :
    ((tableDecision f nodes L).value=true ↔ RestrictedFibreCondition Set.univ (typingOfLetters f fallback)) ∧
    (tableDecision f nodes L).steps≤200*(nodes.length+L.length+2)^5 :=
  ⟨(tableDecision_letter_input K f fallback onto nodes hN hS L hA).trans (all_tests_iff_paper11 K _).symm,
    tableDecision_polynomial f nodes L hS⟩

open P11.FixedTyping.LabelledGraph

omit [DecidableEq A] in
theorem transition_test {Q : Type*} [DecidableEq Q] [Fintype Q] (d : Q→A→Q)
    (states : List Q) (letters : List A) (hState : states.Nodup) (hLetter : letters.Nodup)
    (hS : ∀ q, q∈states) (hL : ∀ a, a∈letters)
    (hN : 0<Fintype.card Q) (hA : 0<letters.length) (K : MinimalIdeal (Generated d)) :
    ∃ b k, LinearRun d states letters b k ∧
      (b=false ↔ RestrictedFibreCondition Set.univ (Generated.typing d)) ∧
      k≤400*Fintype.card Q^2*letters.length := by
  obtain ⟨b,k,hRun,hBad,hCost⟩ := linear_transition_test d states letters hState hLetter hS hL hN hA K
  refine ⟨b,k,hRun,?_,hCost⟩
  rw [all_tests_iff_paper11 K _]
  cases b <;> simp_all

end P13.Diagnostics
