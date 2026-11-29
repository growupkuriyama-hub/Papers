import KuriyamaMathlib.CFG.KernelReduction

/-! Stable-stage soundness for finite-test learners (09 prop:learners).
The reset coverage obligation is separated from the semantic tests.
These theorems quantify over an arbitrary stable grammar and exhausting
test sets; no algorithm execution or convergence is asserted. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

def FactorsOf (L : Set (Word α)) : Set (Word α) :=
  {w | ∃ p q, p++w++q ∈ L}

def ContextsOf (L : Set (Word α)) : Set (Context α) :=
  {c | ∃ w, c.1++w++c.2 ∈ L}

theorem exemplars_subset_factors (L : Set (Word α)) (C : Set (Context α))
    (hne : C.Nonempty) : exemplars L C ⊆ FactorsOf L := by
  intro w hw
  obtain ⟨c,hc⟩ := hne
  exact ⟨c.1,c.2,hw c hc⟩

theorem frames_subset_contexts (L K : Set (Word α)) (hne : K.Nonempty) :
    frames L K ⊆ ContextsOf L := by
  intro c hc
  obtain ⟨w,hw⟩ := hne
  exact ⟨w,hc w hw⟩

theorem rhs_realizes_eventually (X : N → Set (Word α))
    (E : Nat → Set (Word α)) (hmono : Monotone E)
    (hcover : ∀ A x, x ∈ X A → ∃ t, x ∈ E t)
    (rhs : List (MixedSymbol N α)) (w : Word α)
    (hw : RhsRealizes X rhs w) (i : Nat) :
    ∃ t ≥ i, RhsRealizes (fun A => E t ∩ X A) rhs w := by
  induction rhs generalizing w with
  | nil => exact ⟨i,le_rfl,hw⟩
  | cons s rhs ih =>
    cases s with
    | inr a =>
      obtain ⟨v,he,hv⟩ := hw
      obtain ⟨t,ht,hh⟩ := ih v hv
      exact ⟨t,ht,v,he,hh⟩
    | inl A =>
      obtain ⟨x,y,he,hx,hy⟩ := hw
      obtain ⟨t,ht⟩ := hcover A x hx
      obtain ⟨j,hj,hyy⟩ := ih y hy
      let k := max t j
      have hm : ∀ B : N, E j ∩ X B ⊆ E k ∩ X B := by
        intro B w hw
        exact ⟨hmono (Nat.le_max_right t j) hw.1,hw.2⟩
      have htail : RhsRealizes (fun A => E k ∩ X A) rhs y :=
        rhsRealizes_mono hm hyy
      exact ⟨k,hj.trans (Nat.le_max_right t j),x,y,he,
        ⟨hmono (Nat.le_max_left t j) ht,hx⟩,htail⟩

theorem spp_of_target_tests (R : MixedRules N α) (I : Set N)
    (L : Set (Word α)) (X : N → Set (Word α))
    (hclosed : GrammarClosed R X) (hinit : ∀ A ∈ I, X A ⊆ L)
    (hcomplete : L ⊆ grammarLanguage R I) :
    grammarLanguage R I = L ∧ SoundPrefixedPoint R I X := by
  have hs : grammarLanguage R I ⊆ L := by
    rintro w ⟨A,hA,hw⟩
    exact hinit A hA (leastClosed_subset R hclosed A hw)
  have he := Set.Subset.antisymm hs hcomplete
  refine ⟨he,(spp_iff R I X).mpr ⟨hclosed,?_⟩⟩
  intro A hA
  rw [he]
  exact hinit A hA

/-- Stable positive presentations plus reset insertion imply coverage.
If a datum is missing, the next grammar would have to contain it. -/
theorem stable_reset_coverage (L : Set (Word α))
    (D G : Nat → Set (Word α)) (i : Nat)
    (hcover : ∀ w ∈ L, ∃ j ≥ i+1, w ∈ D j)
    (hstable : ∀ j ≥ i, G j = G i)
    (hreset : ∀ j, ¬ (D (j+1) ⊆ G j) → D (j+1) ⊆ G (j+1)) :
    L ⊆ G i := by
  intro w hw
  obtain ⟨j,hj,hd⟩ := hcover w hw
  cases j with
  | zero => omega
  | succ j =>
    have hi : i ≤ j := by omega
    by_contra hn
    have hbad : ¬ (D (j+1) ⊆ G j) := by
      intro hs
      apply hn
      rw [← hstable j hi]
      exact hs hd
    have hh := hreset j hbad hd
    rw [hstable (j+1) (by omega)] at hh
    exact hn hh

theorem stable_dual_sound (R : MixedRules N α) (I : Set N)
    (L : Set (Word α)) (obs : Word α → M) (τ : N → M)
    (C : N → Set (Context α)) (E : Nat → Set (Word α)) (i : Nat)
    (hne : ∀ A, (C A).Nonempty)
    (hmono : Monotone E)
    (hcover : ∀ w ∈ FactorsOf L, ∃ t, w ∈ E t)
    (hvalid : ∀ t ≥ i, ∀ A rhs, R A rhs →
      rhsSet (fun B => E t ∩ (exemplars L (C B) ∩ fiber obs (τ B))) rhs ⊆
        exemplars L (C A) ∩ fiber obs (τ A))
    (hinit : ∀ t ≥ i, ∀ A ∈ I,
      E t ∩ (exemplars L (C A) ∩ fiber obs (τ A)) ⊆ L)
    (hcomplete : L ⊆ grammarLanguage R I) :
    grammarLanguage R I = L ∧ SoundPrefixedPoint R I
      (fun A => exemplars L (C A) ∩ fiber obs (τ A)) := by
  let X := fun A => exemplars L (C A) ∩ fiber obs (τ A)
  have hc : ∀ A w, w ∈ X A → ∃ t, w ∈ E t :=
    fun A w hw => hcover w (exemplars_subset_factors L (C A) (hne A) hw.1)
  apply spp_of_target_tests R I L X _ _ hcomplete
  · apply (closed_iff_rules _ _).mpr
    intro A rhs hr w hw
    obtain ⟨t,ht,hh⟩ := rhs_realizes_eventually X E hmono hc rhs w hw i
    exact hvalid t ht A rhs hr hh
  · intro A hA w hw
    obtain ⟨t,ht⟩ := hc A w hw
    let j := max t i
    exact hinit j (Nat.le_max_right t i) A hA
      ⟨hmono (Nat.le_max_left t i) ht,hw⟩

theorem stable_primal_sound (R : MixedRules N α) (I : Set N)
    (L : Set (Word α)) (obs : Word α → M) (τ : N → M)
    (K : N → Set (Word α)) (J : Nat → Set (Context α)) (i : Nat)
    (hne : ∀ A, (K A).Nonempty)
    (hmono : Monotone J)
    (hcover : ∀ c ∈ ContextsOf L, ∃ t, c ∈ J t)
    (hvalid : ∀ t ≥ i, ∀ A rhs, R A rhs →
      J t ∩ frames L (K A) ⊆ frames L (rhsSet K rhs))
    (hinit : ∀ A ∈ I, K A ⊆ L)
    (hcomplete : L ⊆ grammarLanguage R I)
    (hTyped : RuleFiberConsistent R obs τ)
    (hHom : ∀ A, K A ⊆ fiber obs (τ A)) :
    grammarLanguage R I = L ∧
    SoundPrefixedPoint R I (fun A => closure L (K A)) ∧
    SoundPrefixedPoint R I (fun A => typedClosure L (K A) obs (τ A)) := by
  have hclosed : GrammarClosed R (fun A => closure L (K A)) := by
    apply (closed_iff_rules _ _).mpr
    intro A rhs hr
    apply (subset_closure_iff L (K A) _).mpr
    rw [rhs_frames_insensitive L K _ (fun B => subset_closure L (K B))
      (fun _ _ hw => hw)]
    intro c hc
    obtain ⟨t,ht⟩ := hcover c (frames_subset_contexts L (K A) (hne A) hc)
    let j := max t i
    exact hvalid j (Nat.le_max_right t i) A rhs hr
      ⟨hmono (Nat.le_max_left t i) ht,hc⟩
  have h := spp_of_target_tests R I L _ hclosed
    (fun A hA => (closure_subset_target_iff L (K A)).mpr (hinit A hA)) hcomplete
  refine ⟨h.1,h.2,?_⟩
  have hu : SoundPrefixedPoint R I (fun A => closure (grammarLanguage R I) (K A)) := by
    rw [h.1]
    exact h.2
  have ht := (typed_kernel_spp_iff R I obs τ K hHom hTyped).mpr hu
  rw [h.1] at ht
  exact ht

end KuriyamaMathlib
