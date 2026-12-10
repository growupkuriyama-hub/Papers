import KuriyamaMathlib.CFG.FinitePresentations
import KuriyamaMathlib.Paper09

/-! Grammar-level formulations of typed FCP and FKP, with the exact
strong, weak, very weak distinction of def:typed-props in paper 09.
Theorems here construct witnesses rather than assume grammar-class inclusions. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z t
variable {α : Type u} {N : Type v} {M : Type z} {H : Type t}

def StrongFrame (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (k : Nat) : Prop :=
  ∀ A, TypedFrameGenerated (grammarLanguage R I) (LeastClosedLanguage R A) obs (τ A) k

def VeryWeakFrame (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (k : Nat) : Prop :=
  ∃ X : N → Set (Word α), SoundPrefixedPoint R I X ∧
    ∀ A, TypedFrameGenerated (grammarLanguage R I) (X A) obs (τ A) k

def WeakKernel (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (k : Nat) : Prop :=
  ∀ A, TypedKernelGenerated (grammarLanguage R I)
    (typedClosure (grammarLanguage R I) (LeastClosedLanguage R A) obs (τ A)) obs (τ A) k

def VeryWeakKernel (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (k : Nat) : Prop :=
  ∃ X : N → Set (Word α), SoundPrefixedPoint R I X ∧
    ∀ A, TypedKernelGenerated (grammarLanguage R I) (X A) obs (τ A) k

theorem weakKernel_implies_veryWeak (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (k : Nat)
    (ht : RuleFiberConsistent R obs τ) (hw : WeakKernel R I obs τ k) :
    VeryWeakKernel R I obs τ k :=
  ⟨_,typed_least_closure_spp R I obs τ ht,hw⟩

theorem veryWeakKernel_to_weak_finite [Fintype N]
    (R : MixedRules N α) (I : Set N) (obs : Word α → M) (τ : N → M) (k : Nat)
    (ht : RuleFiberConsistent R obs τ) (hf : FiniteRulePresentation R)
    (hw : VeryWeakKernel R I obs τ k) :
    ∃ R' : MixedRules N α, FiniteRulePresentation R' ∧
      grammarLanguage R' I = grammarLanguage R I ∧ RuleFiberConsistent R' obs τ ∧
      WeakKernel R' I obs τ k := by
  classical
  obtain ⟨X,hX,hgen⟩ := hw
  choose K hcard hHom he using hgen
  have hEq : X = fun A => typedClosure (grammarLanguage R I) (↑(K A)) obs (τ A) :=
    funext he
  rw [hEq] at hX
  obtain ⟨hL,hT,hC⟩ := typed_kernel_to_weak R I obs τ (fun A => ↑(K A)) hHom ht hX
  refine ⟨_,addKernelRules_finite R K hf,hL,hT,?_⟩
  intro A
  refine ⟨K A,hcard A,hHom A,?_⟩
  rw [hC A,hL]

theorem rhsType_factor (fine : Word α → H) (coarse : Word α → M)
    (τ : N → H) (π : H → M) (ef : H) (ec : M)
    (mf : H → H → H) (mc : M → M → M)
    (hπ : ∀ w, coarse w = π (fine w)) (he : π ef = ec)
    (hm : ∀ a b, π (mf a b) = mc (π a) (π b))
    (rhs : List (MixedSymbol N α)) :
    rhsType coarse (fun A => π (τ A)) ec mc rhs =
      π (rhsType fine τ ef mf rhs) := by
  induction rhs with
  | nil => exact he.symm
  | cons a rhs ih =>
    cases a with
    | inl A => simp only [rhsType,ih,hm]
    | inr a => simp only [rhsType,hπ,ih,hm]

theorem veryWeakKernel_coarsen (R : MixedRules N α) (I : Set N)
    (fine : Word α → H) (coarse : Word α → M) (τ : N → H) (π : H → M)
    (hπ : ∀ w, coarse w = π (fine w)) (k : Nat)
    (ht : RuleFiberConsistent R fine τ)
    (hc : RuleFiberConsistent R coarse (fun A => π (τ A)))
    (hw : VeryWeakKernel R I fine τ k) :
    VeryWeakKernel R I coarse (fun A => π (τ A)) k := by
  classical
  obtain ⟨X,hX,hgen⟩ := hw
  choose K hcard hHom he using hgen
  have hEq : X = fun A => typedClosure (grammarLanguage R I) (↑(K A)) fine (τ A) :=
    funext he
  rw [hEq] at hX
  refine ⟨_,typed_kernel_coarsen R I fine coarse τ π hπ (fun A => ↑(K A)) hHom ht hc hX,?_⟩
  intro A
  refine ⟨K A,hcard A,?_,rfl⟩
  intro w hw
  change coarse w = π (τ A)
  rw [hπ,show fine w = τ A from hHom A hw]

theorem frame_refinement_category (L X : Set (Word α)) (fine : Word α → H)
    (coarse : Word α → M) (π : H → M) (hπ : ∀ w, coarse w = π (fine w))
    (μ : M) (ν : H) (hν : π ν = μ) (k : Nat)
    (h : TypedFrameGenerated L X coarse μ k) :
    TypedFrameGenerated L (X ∩ fiber fine ν) fine ν k := by
  obtain ⟨C,hC,rfl⟩ := h
  refine ⟨C,hC,?_⟩
  ext w
  constructor
  · intro hw
    exact ⟨hw.1.1,hw.2⟩
  · intro hw
    refine ⟨⟨hw.1,?_⟩,hw.2⟩
    change coarse w = μ
    rw [hπ,show fine w = ν from hw.2,hν]

theorem strongFrame_refine (R : MixedRules N α) (I : Set N)
    (fine : Word α → H) (coarse : Word α → M) (τ : N → M) (π : H → M)
    (hπ : ∀ w, coarse w = π (fine w))
    (e : H) (mul : H → H → H) (hnil : fine [] = e)
    (happend : ∀ x y, fine (x++y) = mul (fine x) (fine y))
    (ht : RuleFiberConsistent R coarse τ) (k : Nat)
    (hs : StrongFrame R I coarse τ k) :
    StrongFrame (allowedRules R fine e mul (fun A ν => π ν = τ A))
      (allowedInitial I (fun A ν => π ν = τ A)) fine (fun A => A.val.2) k := by
  have hOK : ∀ A w, w ∈ LeastClosedLanguage R A → π (fine w) = τ A := by
    intro A w hw
    rw [← hπ]
    exact leastClosed_typed R coarse τ ht A hw
  intro A
  rw [allowed_language R I fine e mul _ hnil happend hOK,
    allowed_yield R fine e mul _ hnil happend hOK]
  exact frame_refinement_category _ _ fine coarse π hπ _ _ A.property k (hs A.val.1)

theorem veryWeakFrame_refine (R : MixedRules N α) (I : Set N)
    (fine : Word α → H) (coarse : Word α → M) (τ : N → M) (π : H → M)
    (hπ : ∀ w, coarse w = π (fine w))
    (e : H) (mul : H → H → H) (hnil : fine [] = e)
    (happend : ∀ x y, fine (x++y) = mul (fine x) (fine y))
    (ht : RuleFiberConsistent R coarse τ) (k : Nat)
    (hs : VeryWeakFrame R I coarse τ k) :
    VeryWeakFrame (allowedRules R fine e mul (fun A ν => π ν = τ A))
      (allowedInitial I (fun A ν => π ν = τ A)) fine (fun A => A.val.2) k := by
  have hOK : ∀ A w, w ∈ LeastClosedLanguage R A → π (fine w) = τ A := by
    intro A w hw
    rw [← hπ]
    exact leastClosed_typed R coarse τ ht A hw
  obtain ⟨X,hX,hgen⟩ := hs
  refine ⟨_,allowed_spp R I fine e mul _ hnil happend hOK X hX,?_⟩
  intro A
  rw [allowed_language R I fine e mul _ hnil happend hOK]
  exact frame_refinement_category _ _ fine coarse π hπ _ _ A.property k (hgen A.val.1)


/-- The untyped endpoint is represented by the constant observation on
all words, including epsilon. It is deliberately not the paper's s_0,
whose fresh identity separates epsilon from nonempty words. -/
def forgetObservation (w : Word α) : Unit := ()

theorem forget_fiber : fiber (forgetObservation : Word α → Unit) () = Set.univ := by
  ext w
  simp [fiber,forgetObservation]

theorem forget_rule_typed (R : MixedRules N α) :
    RuleFiberConsistent R (forgetObservation : Word α → Unit) (fun _ => ()) := by
  intro X hX A rhs hr w hw
  rfl

theorem forget_frame_iff (L X : Set (Word α)) (k : Nat) :
    TypedFrameGenerated L X forgetObservation () k ↔
      ∃ C : Finset (Context α), C.card ≤ k ∧ X = exemplars L (↑C : Set (Context α)) := by
  simp only [TypedFrameGenerated,forget_fiber,Set.inter_univ]

theorem forget_kernel_iff (L X : Set (Word α)) (k : Nat) :
    TypedKernelGenerated L X forgetObservation () k ↔
      ∃ K : Finset (Word α), K.card ≤ k ∧ X = closure L (↑K : Set (Word α)) := by
  simp [TypedKernelGenerated,typedClosure,forget_fiber]

theorem veryWeakKernel_forget (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (k : Nat)
    (ht : RuleFiberConsistent R obs τ) (hw : VeryWeakKernel R I obs τ k) :
    VeryWeakKernel R I forgetObservation (fun _ => ()) k :=
  veryWeakKernel_coarsen R I obs forgetObservation τ (fun _ => ()) (fun _ => rfl)
    k ht (forget_rule_typed R) hw

theorem rule_typed_coarsen (R : MixedRules N α)
    (fine : Word α → H) (coarse : Word α → M)
    (τ : N → H) (π : H → M) (ef : H) (ec : M)
    (mf : H → H → H) (mc : M → M → M)
    (hπ : ∀ w, coarse w = π (fine w)) (he : π ef = ec)
    (hm : ∀ a b, π (mf a b) = mc (π a) (π b))
    (hnil : coarse [] = ec) (happend : ∀ x y, coarse (x++y) = mc (coarse x) (coarse y))
    (ht : ∀ A rhs, R A rhs → τ A = rhsType fine τ ef mf rhs) :
    RuleFiberConsistent R coarse (fun A => π (τ A)) := by
  apply ruleFiberConsistent_of_types R coarse (fun A => π (τ A)) ec mc hnil happend
  intro A rhs hr
  rw [rhsType_factor fine coarse τ π ef ec mf mc hπ he hm,ht A rhs hr]

end KuriyamaMathlib
