import KuriyamaMathlib.Families.WeakFCPPositiveGrammar
import KuriyamaMathlib.CFG.UniformWrapping

/-! Exact languages of the four simple block-generating
nonterminals H, E, C and J, derived by a reusable grammar theorem. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

theorem powWord_snoc (s : Letter) (n : Nat) :
    powWord s (n+1)=powWord s n++[s] := by
  simp [powWord,List.replicate_add]

theorem wrapIteration_pair (s t : Letter) (n : Nat) :
    wrapIteration [s] [t] n=powWord s n++powWord t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wrapIteration,ih,powWord_snoc t n]
    change [s]++(powWord s n++powWord t n)++[t]=
      ([s]++powWord s n)++(powWord t n++[t])
    simp only [List.append_assoc]

theorem wrapIteration_left (s : Letter) (n : Nat) :
    wrapIteration [s] [] n=powWord s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wrapIteration,ih,List.append_nil]
    rfl

theorem wrapIteration_right (s : Letter) (n : Nat) :
    wrapIteration [] [s] n=powWord s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wrapIteration,List.nil_append,ih,powWord_snoc]

theorem positive_H_yield : LeastClosedLanguage positiveRules H=positiveYield H := by
  rw [uniform_wrap_yield positiveRules H [c] [d] (by intro rhs; simp [positiveRules,positiveRhs])]
  ext w
  simp only [positiveYield,Set.mem_setOf_eq,wrapIteration_pair]

theorem positive_E_yield : LeastClosedLanguage positiveRules E=positiveYield E := by
  rw [uniform_wrap_yield positiveRules E [] [e] (by intro rhs; simp [positiveRules,positiveRhs])]
  ext w
  simp only [positiveYield,Set.mem_setOf_eq,wrapIteration_right]

theorem positive_C_yield : LeastClosedLanguage positiveRules C=positiveYield C := by
  rw [uniform_wrap_yield positiveRules C [c] [] (by intro rhs; simp [positiveRules,positiveRhs])]
  ext w
  simp only [positiveYield,Set.mem_setOf_eq,wrapIteration_left]

theorem positive_J_yield : LeastClosedLanguage positiveRules J=positiveYield J := by
  rw [uniform_wrap_yield positiveRules J [d] [e] (by intro rhs; simp [positiveRules,positiveRhs])]
  ext w
  simp only [positiveYield,Set.mem_setOf_eq,wrapIteration_pair]

end KuriyamaMathlib.WeakFCPWitness
