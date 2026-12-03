import KuriyamaMathlib.Learning.ExtendedExpressions
import KuriyamaMathlib.Learning.ExtendedStageRefutation

/-! Connect the exact stable atom selection to the existing root
quotient and the local refutation. The fixed-J and stabilization
premises are still explicit, rather than assumed to hold for a run. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u
variable {α : Type u} [DecidableEq α]

theorem finiteSample_factors_eventually (D : Nat → Finset (Word α))
    (F : Finset (Word α)) (i : Nat)
    (hmono : ∀ a b, a ≤ b → D a⊆D b)
    (hcover : ∀ w∈F, ∃ t, w∈D t) :
    ∃ t ≥ i, F⊆D t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨i,le_rfl,by simp⟩
  | @insert w F hw ih =>
    obtain ⟨t,ht⟩ := hcover w (by simp)
    obtain ⟨j,hj,hF⟩ := ih (fun v hv => hcover v (Finset.mem_insert_of_mem hv))
    refine ⟨max t j,hj.trans (Nat.le_max_right _ _),?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hmono t _ (Nat.le_max_left _ _) ht
    · exact hmono j _ (Nat.le_max_right _ _) (hF hv)

theorem finiteTarget_test_covers (D : Nat → Finset (Word α))
    (L : Set (Word α)) (F : Finset (Word α)) (hF : (↑F : Set (Word α))=L)
    (i r s : Nat) (hr : 1 ≤ r)
    (hmono : ∀ a b, a ≤ b → D a⊆D b)
    (hcover : ∀ w∈L, ∃ t, w∈D t) :
    ∃ t ≥ i, FactorsOf L ⊆ extendedTestDomain (↑(allSampleFactors (D t))) s r := by
  obtain ⟨t,ht,hsub⟩ := finiteSample_factors_eventually D F i hmono
    (fun w hw => hcover w (hF ▸ hw))
  refine ⟨t,ht,?_⟩
  apply Set.Subset.trans _ (extendedTestDomain_contains _ s r hr)
  intro x hx
  obtain ⟨p,q,hpq⟩ := hx
  have hw : p++x++q∈F := by
    change p++x++q∈(↑F : Set (Word α))
    rw [hF]
    exact hpq
  by_cases he : x=[]
  · subst x
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((sampleFactors_spec _ _).mpr
      ⟨he,p++x++q,hsub hw,p,q,rfl⟩)

namespace BracketedDoubling
open Letter

theorem extended_stable_atom_data_bound
    (D : Nat → Finset (Word Letter)) (Dt : Finset (Word Letter))
    (n r s k i : Nat) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (Γ : Set (ExtendedOp Letter))
    (lt : Context Letter → Context Letter → Prop) (hWF : WellFounded lt)
    (hDt : (↑Dt : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hne : Dt.Nonempty)
    (hmono : ∀ a b, a ≤ b → D a⊆D b)
    (hcover : ∀ w∈FactorsOf (deletedLanguage (n+1)), ∃ t, w∈allSampleFactors (D t))
    (hfull : ∃ j ≥ i, FactorsOf (deletedLanguage (n+1)) ⊆
      extendedTestDomain (↑(allSampleFactors (D j))) s r)
    (hstableN : ∀ j ≥ i,
      ExtendedExpr.labels (queryRepresentatives (deletedLanguage (n+1)) (ContextsOf (↑Dt))
        (extendedTestDomain (↑(allSampleFactors (D j))) s r) lt) Γ k =
      ExtendedExpr.labels (queryRepresentatives (deletedLanguage (n+1)) (ContextsOf (↑Dt))
        (extendedTestDomain (↑(allSampleFactors (D i))) s r) lt) Γ k)
    (hstableR : ∀ j ≥ i,
      ExtendedStageRules
        (ExtendedExpr.labels (queryRepresentatives (deletedLanguage (n+1)) (ContextsOf (↑Dt))
          (extendedTestDomain (↑(allSampleFactors (D j))) s r) lt) Γ k)
        (↑(allSampleFactors (D j))) (ExtendedExpr.denote (deletedLanguage (n+1))) r s =
      ExtendedStageRules
        (ExtendedExpr.labels (queryRepresentatives (deletedLanguage (n+1)) (ContextsOf (↑Dt))
          (extendedTestDomain (↑(allSampleFactors (D i))) s r) lt) Γ k)
        (↑(allSampleFactors (D i))) (ExtendedExpr.denote (deletedLanguage (n+1))) r s) :
    ∃ w∈D i, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  let L := deletedLanguage (n+1)
  let J := ContextsOf (↑Dt : Set (Word Letter))
  let E : Nat → Set (Word Letter) := fun t => ↑(allSampleFactors (D t))
  let T := fun t => extendedTestDomain (E t) s r
  let N := fun t => ExtendedExpr.labels (queryRepresentatives L J (T t) lt) Γ k
  let X := ExtendedExpr.denote L
  obtain ⟨w,hw⟩ := hne
  have hroot : (([],[]) : Context Letter)∈J := ⟨w,by simpa using hw⟩
  obtain ⟨c,hc,he⟩ := root_context_of_sample Dt n ⟨w,hw⟩ hDt
  obtain ⟨A,hA,hXA⟩ := ExtendedExpr.stable_atom_exact L J T lt hWF i k Γ
    hstableN hfull ([],[]) hroot
  have hXA' : X A=L := hXA.trans (empty_root_quotient L)
  obtain ⟨B,hB,hXB⟩ := ExtendedExpr.stable_atom_exact L J T lt hWF i k Γ
    hstableN hfull c hc
  have hXB' : X B=fullLanguage n := hXB.trans he
  have hclosed : GrammarClosed (ExtendedStageRules (N i) (E i) X r s) X := by
    -- Only labels that occur on a retained RHS require factor coverage.
    apply (closed_iff_rules _ _).mpr
    intro C rhs hR v hv
    have hcov : ∀ B, Sum.inl B∈rhs → ∀ x∈X B, ∃ t, x∈E t := by
      intro B hb x hx
      have hguard : ExtendedExpr.guarded B := (hR.1.2.1 B hb).1
      exact hcover x (ExtendedExpr.guarded_subset_factors L B hguard hx)
    have hm : Monotone E := fun a b hab => sampleFactors_monotone (hmono a b hab)
    obtain ⟨t,ht,hv'⟩ := rhs_realizes_eventually_on_rhs X E hm rhs hcov v hv i
    have htR : ExtendedStageRules (N t) (E t) X r s C rhs := by
      rw [show ExtendedStageRules (N t) (E t) X r s =
        ExtendedStageRules (N i) (E i) X r s from hstableR t ht]
      exact hR
    exact htR.2 hv'
  exact extended_stage_data_bound (D i) (N i) X A B n r s hr hs hA hB hXA' hXB' hclosed

end BracketedDoubling
end KuriyamaMathlib
