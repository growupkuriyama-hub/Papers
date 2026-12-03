import KuriyamaMathlib.Families.MarkSemigroup
import KuriyamaMathlib.Families.MarkedRuleCount
import KuriyamaMathlib.Paper09.MarkedUpperBound

/-! Package the typed frame upper bound using the actual surjective
two-element semigroup typing, not only its Boolean observation model.
The production finset must enumerate exactly the declared rules. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1

def valueOfMark : Bool → MarkValue
  | false => .plain
  | true => .marked

theorem valueOfMark_bool (b : Bool) : (valueOfMark b).toBool = b := by
  cases b <;> rfl

theorem map_markValue_injective :
    Function.Injective (Option.map MarkValue.toBool) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => cases h
  | some a =>
    cases b with
    | none => cases h
    | some b =>
      cases a <;> cases b <;> simp_all [MarkValue.toBool]

theorem markTyping_fiber (b : Bool) :
    fiber markTyping.eval (some (valueOfMark b)) = fiber markObs (some b) := by
  ext w
  change markTyping.eval w = some (valueOfMark b) ↔ markObs w = some b
  constructor
  · intro hw
    rw [← markTyping_eval, hw]
    simp [valueOfMark_bool]
  · intro hw
    apply map_markValue_injective
    rw [markTyping_eval, hw]
    simp [valueOfMark_bool]

theorem markRules_semigroup_typed (n : Nat) :
    RuleFiberConsistent (markRules n) markTyping.eval
      (fun A => some (valueOfMark A.2)) := by
  intro X hX A rhs hr
  have hX' : ∀ B, X B ⊆ fiber markObs (some B.2) := by
    intro B
    rw [← markTyping_fiber]
    exact hX B
  rw [markTyping_fiber]
  exact markRules_typed n X hX' A rhs hr

theorem markedGrammar_semigroup_strong_one_frame (k : Nat) (A : MarkNT (k+1)) :
    TypedFrameGenerated (grammarLanguage (markRules (k+1)) {markedStart k})
      (LeastClosedLanguage (markRules (k+1)) A)
      markTyping.eval (some (valueOfMark A.2)) 1 := by
  obtain ⟨C,hC,h⟩ := markedGrammar_strong_one_frame k A
  refine ⟨C,hC,?_⟩
  rw [markTyping_fiber]
  exact h

theorem markedGrammar_frame_presentation (k : Nat) :
    grammarLanguage (markRules (k+1)) {markedStart k} = deletedLanguage (k+1) ∧
    Fintype.card (MarkNT (k+1)) = 2*(k+1) ∧
    (markProductions k).card = 6*(k+1)-4 ∧
    (∀ A rhs, (A,rhs) ∈ markProductions k ↔ markRules (k+1) A rhs) ∧
    (∀ A rhs, markRules (k+1) A rhs → rhs.length ≤ 4) ∧
    RuleFiberConsistent (markRules (k+1)) markTyping.eval
      (fun A => some (valueOfMark A.2)) ∧
    (∀ A, TypedFrameGenerated (grammarLanguage (markRules (k+1)) {markedStart k})
      (LeastClosedLanguage (markRules (k+1)) A)
      markTyping.eval (some (valueOfMark A.2)) 1) := by
  exact ⟨markRules_initial_language k, markNT_card (k+1), markProductions_card k,
    markProductions_iff k, markRules_rhs_bound (k+1),
    markRules_semigroup_typed (k+1), markedGrammar_semigroup_strong_one_frame k⟩

end KuriyamaMathlib.BracketedDoubling
