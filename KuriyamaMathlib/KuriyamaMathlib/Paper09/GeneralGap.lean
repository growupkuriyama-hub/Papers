import KuriyamaMathlib.CFG.IdealRestriction
import KuriyamaMathlib.Paper09.TotalKernelLength

/-! Paper 09 thm:general-gap. Exact integer squared lower bound is used
instead of real square roots. All upper witnesses retain the input
frames; the lower bound quantifies over arbitrary rival grammars. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z v' z'
variable {α : Type u} {N : Type v} {M : Type z}

theorem ideal_eq_delete (O : WordObservation α M) (J : Set M)
    (L : Set (Word α)) (w : Word α)
    (h : L \ {x | O.eval x ∈ J} = {w}) :
    idealLanguage O J L = L \ {w} := by
  ext x
  constructor
  · rintro ⟨hx,ht⟩
    refine ⟨hx,?_⟩
    intro he
    have hb : x ∈ L \ {y | O.eval y ∈ J} := by
      rw [h]
      exact he
    exact hb.2 ht
  · rintro ⟨hx,hn⟩
    refine ⟨hx,?_⟩
    by_contra ht
    have hb : x ∈ L \ {y | O.eval y ∈ J} := ⟨hx,ht⟩
    rw [h] at hb
    exact hn hb

theorem ideal_finite_frame_presentation [Fintype N] [Fintype M]
    (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) [Fintype (IdealNT I J)] (C : N → Finset (Context α))
    (k ell ρ : Nat)
    (hR : ∀ A rhs, R A rhs → ∀ B ∈ I, Sum.inl B ∉ rhs)
    (hJ : TwoSidedIdeal O J)
    (hC : ∀ A ∉ I, ∀ c ∈ C A, ForcesIdeal O J c)
    (hX : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context α))))
    (hf : FiniteRulePresentation R)
    (hk : ∀ A, (C A).card ≤ k)
    (hell : ∀ A c, c ∈ C A → c.1.length+c.2.length ≤ ell)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ) :
    FiniteRulePresentation (idealRules R I O J) ∧
    RuleFiberConsistent (idealRules R I O J) O.eval (fun A => A.val.2) ∧
    grammarLanguage (idealRules R I O J) (idealInitial I J) =
      idealLanguage O J (grammarLanguage R I) ∧
    VeryWeakFrame (idealRules R I O J) (idealInitial I J) O.eval (fun A => A.val.2) k ∧
    Fintype.card (IdealNT I J) ≤ Fintype.card N * Fintype.card M ∧
    (∀ A rhs, idealRules R I O J A rhs → rhs.length ≤ ρ) ∧
    (∀ A : IdealNT I J, ∀ c ∈ C A.val.1, c.1.length+c.2.length ≤ ell) := by
  refine ⟨ideal_rules_finite R I O J hf,ideal_rules_typed R I O J,
    ideal_language R I O J hR,?_,ideal_nt_card I J,
    ideal_rhs_bound R I O J ρ hρ,fun A c hc => hell A.val.1 c hc⟩
  refine ⟨_,ideal_frame_spp R I O J (fun A => ↑(C A)) hR hJ hC hX,?_⟩
  intro A
  exact ⟨C A.val.1,hk A.val.1,rfl⟩

theorem deletion_gap_kernel_bounds [Nonempty α] {B : Type v'} [Fintype B]
    {H : Type z'} (L : Set (Word α)) (hf : L.Finite)
    (prefix tail cleanTail : Word α)
    (hw : prefix++cleanTail ∈ L) (hz : prefix++tail ∈ L)
    (hne : tail ≠ cleanTail)
    (hreplace : ∀ y : Word α, y++tail ∈ L → y++cleanTail ∈ L)
    (Q : MixedRules B α) (starts : Set B)
    (K : B → Finset (Word α)) (obs : Word α → H) (τ : B → H)
    (hL : grammarLanguage Q starts = L \ {prefix++cleanTail})
    (hTyped : RuleFiberConsistent Q obs τ)
    (hHom : ∀ A, (↑(K A) : Set (Word α)) ⊆ fiber obs (τ A))
    (hK : SoundPrefixedPoint Q starts
      (fun A => typedClosure (grammarLanguage Q starts) (↑(K A)) obs (τ A)))
    (κ ρ : Nat) (hκ : ∀ A w, w ∈ K A → w.length ≤ κ)
    (hρ : ∀ A rhs, Q A rhs → rhs.length ≤ ρ)
    (P : Finset (B × List (MixedSymbol B α)))
    (hP : ∀ A rhs, Q A rhs → (A,rhs) ∈ P) :
    prefix.length ≤ ρ * Fintype.card B * max κ 1 ∧
    4 * prefix.length ≤ (productionLength P + kernelLength K)^2 := by
  have hc : CaptureCondition (grammarLanguage Q starts) prefix tail cleanTail := by
    rw [hL]
    exact (one_word_deletion_capture L prefix tail cleanTail hw hz hne hreplace).2
  have hfinite : (grammarLanguage Q starts).Finite := by
    rw [hL]
    exact hf.subset (fun _ hx => hx.1)
  have hU := (typed_kernel_spp_iff Q starts obs τ (fun A => ↑(K A)) hHom hTyped).mp hK
  exact ⟨general_kernel_lower_bound Q starts (fun A => ↑(K A)) hU
      prefix tail cleanTail hc κ ρ hκ hρ hfinite,
    general_kernel_total_length Q starts K hU prefix tail cleanTail hc P hP hfinite⟩

/-- The entire upper and lower statement with a fixed source presentation.
For an untyped rival take the constant Unit observer. -/
theorem general_gap [Nonempty α] [Fintype N] [Fintype M]
    (R : MixedRules N α) (I : Set N) (O : WordObservation α M)
    (J : Set M) [Fintype (IdealNT I J)] (C : N → Finset (Context α))
    (k ell ρ : Nat)
    (hR : ∀ A rhs, R A rhs → ∀ B ∈ I, Sum.inl B ∉ rhs)
    (hJ : TwoSidedIdeal O J)
    (hC : ∀ A ∉ I, ∀ c ∈ C A, ForcesIdeal O J c)
    (hX : SoundPrefixedPoint R I
      (fun A => exemplars (grammarLanguage R I) (↑(C A) : Set (Context α))))
    (hf : FiniteRulePresentation R)
    (hk : ∀ A, (C A).card ≤ k)
    (hell : ∀ A c, c ∈ C A → c.1.length+c.2.length ≤ ell)
    (hρ : ∀ A rhs, R A rhs → rhs.length ≤ ρ)
    (hfinite : (grammarLanguage R I).Finite)
    (prefix tail cleanTail : Word α)
    (hdelete : grammarLanguage R I \ {x | O.eval x ∈ J} = {prefix++cleanTail})
    (hw : prefix++cleanTail ∈ grammarLanguage R I)
    (hz : prefix++tail ∈ grammarLanguage R I)
    (hne : tail ≠ cleanTail)
    (hreplace : ∀ y : Word α, y++tail ∈ grammarLanguage R I →
      y++cleanTail ∈ grammarLanguage R I) :
    (FiniteRulePresentation (idealRules R I O J) ∧
    RuleFiberConsistent (idealRules R I O J) O.eval (fun A => A.val.2) ∧
    grammarLanguage (idealRules R I O J) (idealInitial I J) =
      grammarLanguage R I \ {prefix++cleanTail} ∧
    VeryWeakFrame (idealRules R I O J) (idealInitial I J) O.eval (fun A => A.val.2) k ∧
    Fintype.card (IdealNT I J) ≤ Fintype.card N * Fintype.card M ∧
    (∀ A rhs, idealRules R I O J A rhs → rhs.length ≤ ρ) ∧
    (∀ A : IdealNT I J, ∀ c ∈ C A.val.1, c.1.length+c.2.length ≤ ell)) ∧
    (∀ (B : Type v') [Fintype B] (H : Type z')
      (Q : MixedRules B α) (starts : Set B)
      (K : B → Finset (Word α)) (obs : Word α → H) (τ : B → H),
      grammarLanguage Q starts = grammarLanguage R I \ {prefix++cleanTail} →
      RuleFiberConsistent Q obs τ →
      (∀ A, (↑(K A) : Set (Word α)) ⊆ fiber obs (τ A)) →
      SoundPrefixedPoint Q starts
        (fun A => typedClosure (grammarLanguage Q starts) (↑(K A)) obs (τ A)) →
      ∀ (κ ρ' : Nat), (∀ A w, w ∈ K A → w.length ≤ κ) →
      (∀ A rhs, Q A rhs → rhs.length ≤ ρ') →
      ∀ (P : Finset (B × List (MixedSymbol B α))),
      (∀ A rhs, Q A rhs → (A,rhs) ∈ P) →
      prefix.length ≤ ρ' * Fintype.card B * max κ 1 ∧
      4 * prefix.length ≤ (productionLength P + kernelLength K)^2) := by
  constructor
  · have h := ideal_finite_frame_presentation R I O J C k ell ρ hR hJ hC hX hf hk hell hρ
    rw [ideal_eq_delete O J _ _ hdelete] at h
    exact h
  · intro B hB H Q starts K obs τ hL ht hHom hK κ ρ' hκ hρ' P hP
    exact deletion_gap_kernel_bounds _ hfinite prefix tail cleanTail hw hz hne hreplace
      Q starts K obs τ hL ht hHom hK κ ρ' hκ hρ' P hP

end KuriyamaMathlib
