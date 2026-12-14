import KuriyamaMathlib.CFG.TypedRules

/-! Least-closed CFG semantics, exact on the original mixed rules.
Reusable by the current 01/02 CFG and Paper 09. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem leastClosed_closed (R : MixedRules N α) :
    GrammarClosed R (LeastClosedLanguage R) := by
  apply (closed_iff_rules R _).mpr
  intro A rhs hr w hw
  intro X hX
  exact hX A ⟨rhs, hr, rhsRealizes_mono (leastClosed_subset R hX) hw⟩

theorem leastClosed_spp (R : MixedRules N α) (I : Set N) :
    SoundPrefixedPoint R I (LeastClosedLanguage R) :=
  ⟨leastClosed_closed R, rfl⟩

theorem leastClosed_mono {R R' : MixedRules N α}
    (h : ∀ A rhs, R A rhs → R' A rhs) (A : N) :
    LeastClosedLanguage R A ⊆ LeastClosedLanguage R' A := by
  intro w hw X hX
  apply hw X
  intro B z hz
  rcases hz with ⟨rhs, hr, hz⟩
  exact hX B ⟨rhs, h B rhs hr, hz⟩

theorem leastClosed_typed (R : MixedRules N α) (obs : Word α → M)
    (τ : N → M) (hR : RuleFiberConsistent R obs τ) (A : N) :
    LeastClosedLanguage R A ⊆ fiber obs (τ A) := by
  apply leastClosed_subset R
  apply (closed_iff_rules R _).mpr
  exact hR (fun B => fiber obs (τ B)) (fun _ _ hw => hw)

theorem restrict_spp_to_fibers (R : MixedRules N α) (I : Set N)
    (X : N → Set (Word α)) (obs : Word α → M) (τ : N → M)
    (h : SoundPrefixedPoint R I X) (hR : RuleFiberConsistent R obs τ) :
    SoundPrefixedPoint R I (fun A => X A ∩ fiber obs (τ A)) := by
  have hs := (spp_iff R I X).mp h
  apply (spp_iff R I _).mpr
  constructor
  · apply (closed_iff_rules R _).mpr
    intro A rhs hr w hw
    refine ⟨?_, hR _ (fun _ _ hx => hx.2) A rhs hr hw⟩
    exact (closed_iff_rules R X).mp hs.1 A rhs hr
      (rhsSet_mono (fun _ _ hx => hx.1) rhs hw)
  · intro A hA w hw
    exact hs.2 A hA hw.1

theorem typed_least_closure_spp (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (hR : RuleFiberConsistent R obs τ) :
    SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (LeastClosedLanguage R A) obs (τ A)) :=
  restrict_spp_to_fibers R I _ obs τ
    (closure_spp R I _ (leastClosed_spp R I)) hR

/-- Realizing a concatenation of two right-hand sides. -/
theorem rhs_realizes_append (X : N → Set (Word α))
    (r s : List (MixedSymbol N α)) (x y : Word α)
    (hx : RhsRealizes X r x) (hy : RhsRealizes X s y) :
    RhsRealizes X (r ++ s) (x ++ y) := by
  induction r generalizing x with
  | nil =>
    have he : x = [] := hx
    subst x
    exact hy
  | cons a r ih =>
    cases a with
    | inl A =>
      rcases hx with ⟨u, v, rfl, hu, hv⟩
      exact ⟨u, v ++ y, List.append_assoc u v y, hu, ih v hv⟩
    | inr b =>
      rcases hx with ⟨v, rfl, hv⟩
      exact ⟨v ++ y, rfl, ih v hv⟩

/-- A rule that consists only of terminal symbols realizes its literal word. -/
theorem literal_rhs_realizes (X : N → Set (Word α)) (w : Word α) :
    RhsRealizes X (w.map (Sum.inr : α → MixedSymbol N α)) w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ⟨w, rfl, ih⟩

end KuriyamaMathlib
