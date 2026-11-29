import KuriyamaMathlib.CFG.TerminalWrapping

/-! A self-contained nonterminal with an empty base and one
terminal-wrapping production has exactly the iterated wrapping
language, even inside an arbitrary larger grammar. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def wrapIteration (p q : Word α) : Nat → Word α
  | 0 => []
  | n+1 => p++wrapIteration p q n++q

theorem uniform_wrap_yield [DecidableEq N]
    (R : MixedRules N α) (A : N) (p q : Word α)
    (hr : ∀ rhs, R A rhs ↔ rhs=[] ∨ rhs=wrapRhs A p q) :
    LeastClosedLanguage R A = {w | ∃ n : Nat, w=wrapIteration p q n} := by
  let X : N → Set (Word α) := fun B =>
    if B=A then {w | ∃ n : Nat, w=wrapIteration p q n} else Set.univ
  have hclosed : GrammarClosed R X := by
    apply (closed_iff_rules _ _).mpr
    intro B rhs h w hw
    by_cases hB : B=A
    · subst B
      change w∈X A
      simp only [X,if_pos rfl,Set.mem_setOf_eq]
      rcases (hr rhs).mp h with rfl | rfl
      · exact ⟨0,hw⟩
      · obtain ⟨x,hx,rfl⟩ := (wrapRhs_realizes X A p q w).mp hw
        have hx' : ∃ n : Nat, x=wrapIteration p q n := by simpa [X] using hx
        obtain ⟨n,rfl⟩ := hx'
        exact ⟨n+1,rfl⟩
    · simp [X,hB]
  apply Set.Subset.antisymm
  · intro w hw
    have h := leastClosed_subset R hclosed A hw
    simpa [X] using h
  · rintro w ⟨n,rfl⟩
    induction n with
    | zero => exact derive_literal R A [] ((hr []).mpr (Or.inl rfl))
    | succ n ih =>
      exact derive_wrap R A A p q _ ((hr _).mpr (Or.inr rfl)) ih

end KuriyamaMathlib
