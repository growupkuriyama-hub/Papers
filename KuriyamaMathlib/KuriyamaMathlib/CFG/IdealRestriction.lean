import KuriyamaMathlib.CFG.PrunedRefinement
import KuriyamaMathlib.CFG.ObservationInterface

/-! Ideal restriction of context presentations (Paper 09 prop:ideal).
Initial labels never occur on RHSs; only their disallowed fibres are
pruned. The original contexts are reused verbatim, including empty sets. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def TwoSidedIdeal (O : WordObservation α M) (J : Set M) : Prop :=
  ∀ a b c : M, b ∈ J → O.mul (O.mul a b) c ∈ J

def ForcesIdeal (O : WordObservation α M) (J : Set M) (c : Context α) : Prop :=
  ∀ b : M, O.mul (O.mul (O.eval c.1) b) (O.eval c.2) ∈ J

def idealLanguage (O : WordObservation α M) (J : Set M) (L : Set (Word α)) :
    Set (Word α) := L ∩ {w | O.eval w ∈ J}

def idealAllowed (I : Set N) (J : Set M) (A : N) (m : M) : Prop :=
  A ∈ I → m ∈ J

abbrev IdealNT (I : Set N) (J : Set M) := AllowedNT (idealAllowed I J)

def idealRules (R : MixedRules N α) (I : Set N) (O : WordObservation α M) (J : Set M) :
    MixedRules (IdealNT I J) α :=
  allowedRules R O.eval O.identity O.mul (idealAllowed I J)

def idealInitial (I : Set N) (J : Set M) : Set (IdealNT I J) :=
  allowedInitial I (idealAllowed I J)

theorem ideal_yield (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) (hR : ∀ A rhs, R A rhs → ∀ B ∈ I, Sum.inl B ∉ rhs)
    (A : IdealNT I J) :
    LeastClosedLanguage (idealRules R I O J) A =
      LeastClosedLanguage R A.val.1 ∩ fiber O.eval A.val.2 := by
  apply allowed_yield_rhs R O.eval O.identity O.mul (idealAllowed I J)
    O.eval_nil O.eval_append Iᶜ
  · intro B hB w hw hBI
    exact False.elim (hB hBI)
  · intro B rhs hr C hc hCI
    exact hR B rhs hr C hCI hc

theorem ideal_language (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) (hR : ∀ A rhs, R A rhs → ∀ B ∈ I, Sum.inl B ∉ rhs) :
    grammarLanguage (idealRules R I O J) (idealInitial I J) =
      idealLanguage O J (grammarLanguage R I) := by
  ext w
  constructor
  · rintro ⟨A,hA,hw⟩
    rw [ideal_yield R I O J hR] at hw
    refine ⟨⟨A.val.1,hA,hw.1⟩,?_⟩
    have ht : O.eval w = A.val.2 := hw.2
    change O.eval w ∈ J
    rw [ht]
    exact A.property hA
  · rintro ⟨⟨A,hA,hw⟩,ht⟩
    let B : IdealNT I J := ⟨(A,O.eval w),fun _ => ht⟩
    refine ⟨B,hA,?_⟩
    rw [ideal_yield R I O J hR]
    exact ⟨hw,rfl⟩

theorem exemplars_ideal_fiber_eq (O : WordObservation α M) (J : Set M)
    (L : Set (Word α)) (C : Set (Context α)) (m : M)
    (hJ : TwoSidedIdeal O J)
    (h : m ∈ J ∨ ∀ c ∈ C, ForcesIdeal O J c) :
    exemplars (idealLanguage O J L) C ∩ fiber O.eval m =
      exemplars L C ∩ fiber O.eval m := by
  apply Set.Subset.antisymm
  · rintro w ⟨hw,ht⟩
    exact ⟨fun c hc => (hw c hc).1,ht⟩
  · rintro w ⟨hw,ht⟩
    refine ⟨?_,ht⟩
    intro c hc
    refine ⟨hw c hc,?_⟩
    change O.eval (c.1++w++c.2) ∈ J
    rw [O.eval_append,O.eval_append,show O.eval w=m from ht]
    rcases h with hm | hC
    · exact hJ _ _ _ hm
    · exact hC c hc m

theorem ideal_context_eq (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) (C : N → Set (Context α))
    (hR : ∀ A rhs, R A rhs → ∀ B ∈ I, Sum.inl B ∉ rhs)
    (hJ : TwoSidedIdeal O J)
    (hC : ∀ A ∉ I, ∀ c ∈ C A, ForcesIdeal O J c)
    (A : IdealNT I J) :
    exemplars (grammarLanguage (idealRules R I O J) (idealInitial I J)) (C A.val.1) ∩
      fiber O.eval A.val.2 =
    exemplars (grammarLanguage R I) (C A.val.1) ∩ fiber O.eval A.val.2 := by
  rw [ideal_language R I O J hR]
  apply exemplars_ideal_fiber_eq O J _ _ _ hJ
  by_cases hA : A.val.1 ∈ I
  · exact Or.inl (A.property hA)
  · exact Or.inr (hC _ hA)

theorem ideal_frame_spp (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) (C : N → Set (Context α))
    (hR : ∀ A rhs, R A rhs → ∀ B ∈ I, Sum.inl B ∉ rhs)
    (hJ : TwoSidedIdeal O J)
    (hC : ∀ A ∉ I, ∀ c ∈ C A, ForcesIdeal O J c)
    (hX : SoundPrefixedPoint R I (fun A => exemplars (grammarLanguage R I) (C A))) :
    SoundPrefixedPoint (idealRules R I O J) (idealInitial I J)
      (fun A => exemplars (grammarLanguage (idealRules R I O J) (idealInitial I J))
        (C A.val.1) ∩ fiber O.eval A.val.2) := by
  have he : (fun A : IdealNT I J =>
      exemplars (grammarLanguage (idealRules R I O J) (idealInitial I J)) (C A.val.1) ∩
        fiber O.eval A.val.2) =
      (fun A : IdealNT I J =>
        exemplars (grammarLanguage R I) (C A.val.1) ∩ fiber O.eval A.val.2) :=
    funext (ideal_context_eq R I O J C hR hJ hC)
  rw [he]
  apply (spp_iff _ _ _).mpr
  refine ⟨allowed_family_closed R O.eval O.identity O.mul (idealAllowed I J)
    O.eval_nil O.eval_append _ hX.1,?_⟩
  intro A hA w hw
  rw [ideal_language R I O J hR]
  refine ⟨((spp_iff R I _).mp hX).2 A.val.1 hA hw.1,?_⟩
  change O.eval w ∈ J
  rw [show O.eval w = A.val.2 from hw.2]
  exact A.property hA

theorem ideal_frame_strong (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) (C : N → Set (Context α))
    (hR : ∀ A rhs, R A rhs → ∀ B ∈ I, Sum.inl B ∉ rhs)
    (hJ : TwoSidedIdeal O J)
    (hC : ∀ A ∉ I, ∀ c ∈ C A, ForcesIdeal O J c)
    (hX : ∀ A, LeastClosedLanguage R A = exemplars (grammarLanguage R I) (C A))
    (A : IdealNT I J) :
    LeastClosedLanguage (idealRules R I O J) A =
      exemplars (grammarLanguage (idealRules R I O J) (idealInitial I J))
        (C A.val.1) ∩ fiber O.eval A.val.2 := by
  rw [ideal_yield R I O J hR,hX A.val.1,ideal_context_eq R I O J C hR hJ hC]

theorem ideal_rules_typed (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) :
    RuleFiberConsistent (idealRules R I O J) O.eval (fun A => A.val.2) :=
  allowedRules_typed R O.eval O.identity O.mul (idealAllowed I J) O.eval_nil O.eval_append

theorem ideal_rules_finite (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) [Fintype (IdealNT I J)] (hf : FiniteRulePresentation R) :
    FiniteRulePresentation (idealRules R I O J) :=
  allowedRules_finite R O.eval O.identity O.mul (idealAllowed I J) hf

theorem ideal_nt_card [Fintype N] [Fintype M]
    (I : Set N) (J : Set M) [Fintype (IdealNT I J)] :
    Fintype.card (IdealNT I J) ≤ Fintype.card N * Fintype.card M := by
  simpa only [Fintype.card_prod] using
    Fintype.card_le_of_injective (fun A : IdealNT I J => A.val)
      (fun A B h => Subtype.ext h)

theorem ideal_rhs_bound (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) (ρ : Nat) (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (A : IdealNT I J) (rhs : List (MixedSymbol (IdealNT I J) α))
    (hr : idealRules R I O J A rhs) : rhs.length ≤ ρ := by
  have h := hρ A.val.1 (rhs.map allowedErase) hr.1
  simpa only [List.length_map] using h

end KuriyamaMathlib
