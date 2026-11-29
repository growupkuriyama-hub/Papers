import KuriyamaMathlib.CFG.LeastSemantics

/-! Adding the kernel words as literal rules (KY2017 Prop. 10).
This is the common mathematical step behind Paper 09 prop:duality(a).
Finiteness of the grammar extension is a separate presentation obligation. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z z'
variable {α : Type u} {N : Type v} {M : Type z}

def addKernelRules (R : MixedRules N α) (K : N → Set (Word α)) :
    MixedRules N α :=
  fun A rhs => R A rhs ∨
    ∃ w ∈ K A, rhs = w.map (Sum.inr : α → MixedSymbol N α)

theorem literal_rhs_unique (X : N → Set (Word α)) (e w : Word α)
    (hw : RhsRealizes X (e.map (Sum.inr : α → MixedSymbol N α)) w) :
    w = e := by
  induction e generalizing w with
  | nil => exact hw
  | cons a e ih =>
    rcases hw with ⟨t, rfl, ht⟩
    exact congrArg (List.cons a) (ih t ht)

theorem addKernelRules_closed (R : MixedRules N α) (K X : N → Set (Word α))
    (hR : GrammarClosed R X) (hK : ∀ A, K A ⊆ X A) :
    GrammarClosed (addKernelRules R K) X := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  rcases hr with hr | ⟨e, he, rfl⟩
  · exact hR A ⟨rhs, hr, hw⟩
  · rw [literal_rhs_unique X e w hw]
    exact hK A he

theorem kernel_subset_augmented_yields (R : MixedRules N α)
    (K : N → Set (Word α)) (A : N) :
    K A ⊆ LeastClosedLanguage (addKernelRules R K) A := by
  intro w hw
  exact leastClosed_closed (addKernelRules R K) A
    ⟨w.map Sum.inr, Or.inr ⟨w, hw, rfl⟩, literal_rhs_realizes _ w⟩

theorem addKernelRules_preserves_language (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α))
    (h : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A))) :
    grammarLanguage (addKernelRules R K) I = grammarLanguage R I := by
  let L := grammarLanguage R I
  have hc := addKernelRules_closed R K _ h.1 (fun A => subset_closure L (K A))
  apply Set.Subset.antisymm
  · rintro w ⟨A, hA, hw⟩
    exact ((spp_iff R I _).mp h).2 A hA
      (leastClosed_subset (addKernelRules R K) hc A hw)
  · rintro w ⟨A, hA, hw⟩
    exact ⟨A, hA, leastClosed_mono (fun _ _ hr => Or.inl hr) A hw⟩

theorem addKernelRules_closure_eq (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α))
    (h : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)))
    (A : N) :
    closure (grammarLanguage R I) (LeastClosedLanguage (addKernelRules R K) A) =
      closure (grammarLanguage R I) (K A) := by
  let L := grammarLanguage R I
  have hc := addKernelRules_closed R K _ h.1 (fun B => subset_closure L (K B))
  apply Set.Subset.antisymm
  · have hs := closure_mono L (leastClosed_subset (addKernelRules R K) hc A)
    rw [closure_idempotent] at hs
    exact hs
  · exact closure_mono L (kernel_subset_augmented_yields R K A)

theorem addKernelRules_typed (R : MixedRules N α) (K : N → Set (Word α))
    (obs : Word α → M) (τ : N → M) (hR : RuleFiberConsistent R obs τ)
    (hK : ∀ A, K A ⊆ fiber obs (τ A)) :
    RuleFiberConsistent (addKernelRules R K) obs τ := by
  have hc : GrammarClosed R (fun A => fiber obs (τ A)) :=
    (closed_iff_rules R _).mpr (hR _ (fun _ _ h => h))
  have hnew := addKernelRules_closed R K _ hc hK
  intro X hX A rhs hr
  exact (rhsSet_mono hX rhs).trans ((closed_iff_rules _ _).mp hnew A rhs hr)

theorem typed_kernel_to_weak (R : MixedRules N α) (I : Set N)
    (obs : Word α → M) (τ : N → M) (K : N → Set (Word α))
    (hK : ∀ A, K A ⊆ fiber obs (τ A)) (hR : RuleFiberConsistent R obs τ)
    (h : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) obs (τ A))) :
    grammarLanguage (addKernelRules R K) I = grammarLanguage R I ∧
    RuleFiberConsistent (addKernelRules R K) obs τ ∧
    ∀ A, typedClosure (grammarLanguage (addKernelRules R K) I)
      (LeastClosedLanguage (addKernelRules R K) A) obs (τ A) =
      typedClosure (grammarLanguage R I) (K A) obs (τ A) := by
  have hu := (typed_kernel_spp_iff R I obs τ K hK hR).mp h
  have he := addKernelRules_preserves_language R I K hu
  refine ⟨he, addKernelRules_typed R K obs τ hR hK, ?_⟩
  intro A
  rw [he]
  unfold typedClosure
  rw [addKernelRules_closure_eq R I K hu A]

/-- On the same grammar, forgetting a finer kernel typing is sound
whenever the coarser typing is rule-consistent. -/
theorem typed_kernel_coarsen {M' : Type z'} (R : MixedRules N α) (I : Set N)
    (fine : Word α → M') (coarse : Word α → M)
    (τ : N → M') (π : M' → M) (hπ : ∀ w, coarse w = π (fine w))
    (K : N → Set (Word α)) (hK : ∀ A, K A ⊆ fiber fine (τ A))
    (hf : RuleFiberConsistent R fine τ)
    (hc : RuleFiberConsistent R coarse (fun A => π (τ A)))
    (h : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) fine (τ A))) :
    SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (K A) coarse (π (τ A))) := by
  have hKc : ∀ A, K A ⊆ fiber coarse (π (τ A)) := by
    intro A w hw
    have ht : fine w = τ A := hK A hw
    change coarse w = π (τ A)
    rw [hπ, ht]
  exact (typed_kernel_spp_iff R I coarse (fun A => π (τ A)) K hKc hc).mpr
    ((typed_kernel_spp_iff R I fine τ K hK hf).mp h)

end KuriyamaMathlib
