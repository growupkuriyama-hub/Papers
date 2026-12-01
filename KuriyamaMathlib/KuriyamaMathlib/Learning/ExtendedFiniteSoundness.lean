import KuriyamaMathlib.Learning.ExtendedFiniteConvergence
import KuriyamaMathlib.CFG.GrammarHomomorphism

/-! Separate the stable soundness direction from coverage. The
finite-target correctness result needs a full-data reset coverage
lemma, not merely stabilization. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open ExtendedExpr
variable {α : Type} [DecidableEq α]

theorem extended_run_stable_closed
    (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r s k i : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w ∈ L, ∃ t, w ∈ D t)
    (hs : ExtendedStabilizes D L r s k i Γ lt) :
    GrammarClosed (extendedRunRules D L r s k Γ lt i) (denote L) := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  let E : Nat → Set (Word α) := fun t => ↑(allSampleFactors (D t))
  have hcov : ∀ B, Sum.inl B ∈ rhs → ∀ x ∈ denote L B, ∃ t, x ∈ E t := by
    intro B hb x hx
    have hg : guarded B := (hr.1.2.1 B hb).1
    exact sampleFactors_exhaust D L hc x (guarded_subset_factors L B hg hx)
  have hmono : Monotone E := fun a b hab => sampleFactors_monotone (hm a b hab)
  obtain ⟨t,ht,hv⟩ := rhs_realizes_eventually_on_rhs (denote L) E hmono rhs hcov w hw i
  have hrt : extendedRunRules D L r s k Γ lt t A rhs := by
    rw [(hs t ht).2]
    exact hr
  exact hrt.2 hv

def extendedRunLanguage (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) (i : Nat) :=
  grammarLanguage (extendedRunRules D L r s k Γ lt i) {atom ([],[])}

theorem extended_run_language_eq_stage (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) (i : Nat) :
    extendedRunLanguage D L r s k Γ lt i =
      extendedGrammar L (ContextsOf (↑(extendedReset D L r s k Γ lt i))) (D i) r s k Γ lt := rfl

theorem extended_run_stable_sound
    (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r s k i : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w ∈ L, ∃ t, w ∈ D t)
    (hs : ExtendedStabilizes D L r s k i Γ lt) :
    extendedRunLanguage D L r s k Γ lt i ⊆ L := by
  have hcl := extended_run_stable_closed D L r s k i Γ lt hm hc hs
  rintro w ⟨A,hA,hw⟩
  have he : A = atom ([],[]) := hA
  subst A
  have hh := leastClosed_subset _ hcl _ hw
  rw [empty_context_atom_denote] at hh
  exact hh

theorem extended_finite_stable_correct
    (D : Nat → Finset (Word α)) (L : Set (Word α))
    (F : Finset (Word α)) (hF : (↑F : Set (Word α)) = L)
    (r s k i : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w ∈ L, ∃ t, w ∈ D t)
    (hfull : L ⊆ extendedGrammar L (ContextsOf (↑F)) F r s k Γ lt)
    (hs : ExtendedStabilizes D L r s k i Γ lt) :
    extendedRunLanguage D L r s k Γ lt i = L ∧
    SoundPrefixedPoint (extendedRunRules D L r s k Γ lt i) {atom ([],[])} (denote L) := by
  classical
  obtain ⟨j,hj⟩ := finiteSample_eventually_constant D L F hF hD hm hc
  let t := max i j
  have hit : i ≤ t := Nat.le_max_left _ _
  have hjt : j ≤ t := Nat.le_max_right _ _
  have hnext : D (t+1) = F := hj _ (by omega)
  have heq : ∀ l ≥ i, extendedRunLanguage D L r s k Γ lt l =
      extendedRunLanguage D L r s k Γ lt i := by
    intro l hl
    unfold extendedRunLanguage
    rw [(hs l hl).2]
  have hcomplete : L ⊆ extendedRunLanguage D L r s k Γ lt i := by
    by_cases hg : (↑(D (t+1)) : Set (Word α)) ⊆
        extendedGrammar L (ContextsOf (↑(extendedReset D L r s k Γ lt t))) (D t) r s k Γ lt
    · rw [hnext,hF,← extended_run_language_eq_stage,heq t hit] at hg
      exact hg
    · have hreset : extendedReset D L r s k Γ lt (t+1) = F := by
        rw [extendedReset,if_neg hg,hnext]
      have hh : L ⊆ extendedRunLanguage D L r s k Γ lt (t+1) := by
        rw [extended_run_language_eq_stage,hreset,hnext]
        exact hfull
      rw [heq (t+1) (by omega)] at hh
      exact hh
  have hlang := Set.Subset.antisymm
    (extended_run_stable_sound D L r s k i Γ lt hm hc hs) hcomplete
  refine ⟨hlang,?_⟩
  apply (spp_iff _ _ _).mpr
  refine ⟨extended_run_stable_closed D L r s k i Γ lt hm hc hs,?_⟩
  intro A hA w hw
  have he : A = atom ([],[]) := hA
  subst A
  rw [empty_context_atom_denote] at hw
  exact hcomplete hw

end KuriyamaMathlib
