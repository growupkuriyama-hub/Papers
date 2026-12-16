import P13.CappedCompilerDecode
import P13.CappedCompiledThickness
import P13.CappedNativeContext

/-! The actual normalized grammar satisfies the admissibility premises
for the ordinary learner and the single-letter hypothesis for the capped
witness analysis. -/
namespace P13.MCFG.CappedPrivateLabels

open P11.FixedTyping P13.Lower P13.Completion P13.TupleContext
open CappedRowAlignment CappedDisplayBound CappedNativeFactorCount
open P13.MCFG.FanOne (RuleId)
open P13.MCFG.TupleLearning.NativeLearner (castRule)
variable {A N S : Type} [Semigroup S]
variable (G : CountedMCFG A N)

def SingletonRows {n d : ℕ} {ar : Fin n → ℕ} (q : Rule A d ar) : Prop :=
  ∀ i, solitary ((q.body i).map token)

private theorem cast_solitary {n d e : ℕ} {ar br : Fin n → ℕ}
    (h : d = e) (h' : ar = br) (p : Rule A d ar) (hp : SingletonRows p) :
    SingletonRows (castRule h h' p) := by
  subst e
  subst br
  exact hp

private theorem unary_solitary {d : ℕ} (e : CappedUnaryAdapter.Edit A d) :
    SingletonRows (CappedUnaryAdapter.rule e) := by
  intro i
  change solitary ((CappedUnaryAdapter.row e i).map token)
  by_cases h : i = e.component
  · cases he : e.onLeft <;> simp [CappedUnaryAdapter.row,h,he,token,solitary]
  · simp [CappedUnaryAdapter.row,h,token,solitary]

theorem compiled_singleton (X : Label G) (p : Shape A (Label G) (fan G) X)
    (hp : p ∈ (compiled G).rules X) : SingletonRows p.template := by
  obtain ⟨tag,he⟩ := hp
  change SingletonRows (⟨X,p⟩ : RuleId (skeleton G)).2.template
  rw [←he]
  rcases tag with q | (⟨q,i,k⟩ | ⟨q,k⟩)
  · exact cast_solitary _ _ _ (fun j => core_singleton_blocks (q.val.2.template.body j))
  · exact cast_solitary _ _ _ (unary_solitary _)
  · exact cast_solitary _ _ _ (unary_solitary _)

theorem compiled_admitted [Fintype N] (s : PosWord A →ₙ* S)
    {τ f h : ℕ} (ha : Admitted s G τ f h) :
    Admitted s (counted G) τ f h := by
  refine ⟨compiled_good G ha.1,fan_bound G f ha.2.1,compiled_each_label G ha.2.2.1,
    ha.2.2.2.1,compiled_thickness G ha.2.2.2.2.1,?_⟩
  rw [compiled_language_eq G]
  exact ha.2.2.2.2.2

end P13.MCFG.CappedPrivateLabels
