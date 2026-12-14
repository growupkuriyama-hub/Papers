import KuriyamaMathlib.CFG.ObservationInterface

/-! Language classes for finite grammars. Nonterminal sets are
existentially quantified, so augmentation and refinement need not
preserve a particular grammar. Small types suffice for all finite
alphabets and grammars in the manuscript. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1

inductive PresentationKind
  | strongFrame | weakFrame | veryWeakFrame
  | strongKernel | weakKernel | veryWeakKernel

def GrammarProperty {α N M : Type} (O : WordObservation α M)
    (kind : PresentationKind) (k : Nat) (R : MixedRules N α)
    (I : Set N) (τ : N → M) : Prop :=
  match kind with
  | .strongFrame => StrongFrame R I O.eval τ k
  | .weakFrame => ∀ A, TypedFrameGenerated (grammarLanguage R I)
      (typedClosure (grammarLanguage R I) (LeastClosedLanguage R A) O.eval (τ A))
      O.eval (τ A) k
  | .veryWeakFrame => VeryWeakFrame R I O.eval τ k
  | .strongKernel => ∀ A, TypedKernelGenerated (grammarLanguage R I)
      (LeastClosedLanguage R A) O.eval (τ A) k
  | .weakKernel => WeakKernel R I O.eval τ k
  | .veryWeakKernel => VeryWeakKernel R I O.eval τ k

def LanguageClass {α M : Type} (O : WordObservation α M)
    (kind : PresentationKind) (k : Nat) : Set (Set (Word α)) :=
  {L | ∃ (N : Type) (_ : Fintype N) (R : MixedRules N α)
    (I : Set N) (τ : N → M),
      FiniteRulePresentation R ∧ grammarLanguage R I = L ∧
      RuleFiberConsistent R O.eval τ ∧ GrammarProperty O kind k R I τ}

theorem kernel_class_weak_eq_veryWeak {α M : Type} (O : WordObservation α M) (k : Nat) :
    LanguageClass O .weakKernel k = LanguageClass O .veryWeakKernel k := by
  ext L
  constructor
  · rintro ⟨N,hN,R,I,τ,hf,hL,ht,hp⟩
    exact ⟨N,hN,R,I,τ,hf,hL,ht,weakKernel_implies_veryWeak R I O.eval τ k ht hp⟩
  · rintro ⟨N,hN,R,I,τ,hf,hL,ht,hp⟩
    letI : Fintype N := hN
    obtain ⟨R',hf',he,ht',hp'⟩ := veryWeakKernel_to_weak_finite R I O.eval τ k ht hf hp
    exact ⟨N,hN,R',I,τ,hf',he.trans hL,ht',hp'⟩

theorem kernel_class_antitone {α M H : Type}
    {coarse : WordObservation α M} {fine : WordObservation α H}
    (r : ObservationRefinement coarse fine) (k : Nat) :
    LanguageClass fine .veryWeakKernel k ⊆ LanguageClass coarse .veryWeakKernel k := by
  rintro L ⟨N,hN,R,I,τ,hf,hL,ht,hp⟩
  have hc := r.coarsen_rules R τ ht
  exact ⟨N,hN,R,I,fun A => r.factor (τ A),hf,hL,hc,
    veryWeakKernel_coarsen R I fine.eval coarse.eval τ r.factor r.factor_eval k ht hc hp⟩

theorem weak_kernel_class_antitone {α M H : Type}
    {coarse : WordObservation α M} {fine : WordObservation α H}
    (r : ObservationRefinement coarse fine) (k : Nat) :
    LanguageClass fine .weakKernel k ⊆ LanguageClass coarse .weakKernel k := by
  rw [kernel_class_weak_eq_veryWeak fine, kernel_class_weak_eq_veryWeak coarse]
  exact kernel_class_antitone r k

theorem strong_frame_class_monotone {α M H : Type} [Fintype H]
    {coarse : WordObservation α M} {fine : WordObservation α H}
    (r : ObservationRefinement coarse fine) (k : Nat) :
    LanguageClass coarse .strongFrame k ⊆ LanguageClass fine .strongFrame k := by
  classical
  rintro L ⟨N,hN,R,I,τ,hf,hL,ht,hp⟩
  letI : Fintype N := hN
  let ok : N → H → Prop := fun A ν => r.factor ν = τ A
  letI : Fintype (AllowedNT ok) := Fintype.ofFinite _
  have hOK : ∀ A w, w ∈ LeastClosedLanguage R A → ok A (fine.eval w) := by
    intro A w hw
    change r.factor (fine.eval w) = τ A
    rw [← r.factor_eval]
    exact leastClosed_typed R coarse.eval τ ht A hw
  exact ⟨AllowedNT ok,inferInstance,allowedRules R fine.eval fine.identity fine.mul ok,
    allowedInitial I ok,fun A => A.val.2,
    allowedRules_finite R fine.eval fine.identity fine.mul ok hf,
    (allowed_language R I fine.eval fine.identity fine.mul ok fine.eval_nil fine.eval_append hOK).trans hL,
    allowedRules_typed R fine.eval fine.identity fine.mul ok fine.eval_nil fine.eval_append,
    strongFrame_refine R I fine.eval coarse.eval τ r.factor r.factor_eval
      fine.identity fine.mul fine.eval_nil fine.eval_append ht k hp⟩

theorem veryWeak_frame_class_monotone {α M H : Type} [Fintype H]
    {coarse : WordObservation α M} {fine : WordObservation α H}
    (r : ObservationRefinement coarse fine) (k : Nat) :
    LanguageClass coarse .veryWeakFrame k ⊆ LanguageClass fine .veryWeakFrame k := by
  classical
  rintro L ⟨N,hN,R,I,τ,hf,hL,ht,hp⟩
  letI : Fintype N := hN
  let ok : N → H → Prop := fun A ν => r.factor ν = τ A
  letI : Fintype (AllowedNT ok) := Fintype.ofFinite _
  have hOK : ∀ A w, w ∈ LeastClosedLanguage R A → ok A (fine.eval w) := by
    intro A w hw
    change r.factor (fine.eval w) = τ A
    rw [← r.factor_eval]
    exact leastClosed_typed R coarse.eval τ ht A hw
  exact ⟨AllowedNT ok,inferInstance,allowedRules R fine.eval fine.identity fine.mul ok,
    allowedInitial I ok,fun A => A.val.2,
    allowedRules_finite R fine.eval fine.identity fine.mul ok hf,
    (allowed_language R I fine.eval fine.identity fine.mul ok fine.eval_nil fine.eval_append hOK).trans hL,
    allowedRules_typed R fine.eval fine.identity fine.mul ok fine.eval_nil fine.eval_append,
    veryWeakFrame_refine R I fine.eval coarse.eval τ r.factor r.factor_eval
      fine.identity fine.mul fine.eval_nil fine.eval_append ht k hp⟩

/-- All positive inclusions/equalities of prop:duality at the language-class
level, including the genuinely untyped endpoint. No strictness is claimed. -/
theorem observation_duality_classes {α S H : Type}
    [Semigroup S] [Fintype S] [Semigroup H] [Fintype H]
    (s : FiniteSemigroupTyping α S) (h : FiniteSemigroupTyping α H)
    (r : ObservationRefinement s.observation h.observation) (k : Nat) :
    LanguageClass s.observation .weakKernel k = LanguageClass s.observation .veryWeakKernel k ∧
    LanguageClass h.observation .veryWeakKernel k ⊆ LanguageClass s.observation .veryWeakKernel k ∧
    LanguageClass s.observation .veryWeakKernel k ⊆ LanguageClass (untypedObservation α) .veryWeakKernel k ∧
    LanguageClass (untypedObservation α) .veryWeakKernel k = LanguageClass (untypedObservation α) .weakKernel k ∧
    LanguageClass (untypedObservation α) .veryWeakFrame k ⊆ LanguageClass s.observation .veryWeakFrame k ∧
    LanguageClass s.observation .veryWeakFrame k ⊆ LanguageClass h.observation .veryWeakFrame k ∧
    LanguageClass (untypedObservation α) .strongFrame k ⊆ LanguageClass s.observation .strongFrame k ∧
    LanguageClass s.observation .strongFrame k ⊆ LanguageClass h.observation .strongFrame k :=
  ⟨kernel_class_weak_eq_veryWeak _ _, kernel_class_antitone r k,
    kernel_class_antitone (ObservationRefinement.forget s.observation) k,
    (kernel_class_weak_eq_veryWeak _ _).symm,
    veryWeak_frame_class_monotone (ObservationRefinement.forget s.observation) k,
    veryWeak_frame_class_monotone r k,
    strong_frame_class_monotone (ObservationRefinement.forget s.observation) k,
    strong_frame_class_monotone r k⟩

end KuriyamaMathlib
