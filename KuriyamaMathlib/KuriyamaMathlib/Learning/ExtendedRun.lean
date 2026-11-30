import KuriyamaMathlib.Learning.ExtendedStableAtoms

/-! Algorithm 3, indexed from the first positive datum (stage zero
here corresponds to stage one in the source). The empty initial
grammar forces the first reset. Subsequent stages retain J exactly
when the accumulated sample is covered by the previous grammar. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u
variable {α : Type} [DecidableEq α]

def extendedLabels (L : Set (Word α)) (J : Set (Context α))
    (D : Finset (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) :=
  ExtendedExpr.labels (queryRepresentatives L J
    (extendedTestDomain (↑(allSampleFactors D)) s r) lt) Γ k

def extendedGrammar (L : Set (Word α)) (J : Set (Context α))
    (D : Finset (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) : Set (Word α) :=
  grammarLanguage
    (ExtendedStageRules (extendedLabels L J D r s k Γ lt)
      (↑(allSampleFactors D)) (ExtendedExpr.denote L) r s)
    {ExtendedExpr.atom ([],[])}

noncomputable def extendedReset (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) : Nat → Finset (Word α)
  | 0 => D 0
  | t+1 => by
    classical
    let old := extendedReset D L r s k Γ lt t
    exact if (↑(D (t+1)) : Set (Word α)) ⊆
      extendedGrammar L (ContextsOf (↑old)) (D t) r s k Γ lt
      then old else D (t+1)

theorem extendedReset_subsample (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b) (t : Nat) :
    extendedReset D L r s k Γ lt t ⊆ D t := by
  classical
  induction t with
  | zero => exact fun _ h => h
  | succ t ih =>
    rw [extendedReset]
    split
    · exact fun _ h => hm t (t+1) (by omega) (ih h)
    · exact fun _ h => h

theorem extendedReset_nonempty (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hD : ∀ t, (D t).Nonempty) (t : Nat) :
    (extendedReset D L r s k Γ lt t).Nonempty := by
  classical
  induction t with
  | zero => exact hD 0
  | succ t ih =>
    rw [extendedReset]
    split
    · exact ih
    · exact hD (t+1)

theorem extendedReset_fixed_of_coverage (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) (i : Nat)
    (hcover : ∀ t ≥ i, (↑(D (t+1)) : Set (Word α)) ⊆
      extendedGrammar L (ContextsOf (↑(extendedReset D L r s k Γ lt t)))
        (D t) r s k Γ lt) :
    ∀ t ≥ i, extendedReset D L r s k Γ lt t =
      extendedReset D L r s k Γ lt i := by
  classical
  intro t ht
  induction t with
  | zero => have hi : i=0 := by omega
            subst i
            rfl
  | succ t ih =>
    by_cases he : t+1=i
    · rw [he]
    · have ht' : i≤t := by omega
      rw [extendedReset]
      simp only [hcover t ht',if_true]
      exact ih ht'


theorem extendedReset_monotone (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b) :
    Monotone (extendedReset D L r s k Γ lt) := by
  apply monotone_nat_of_le_succ
  intro t
  classical
  rw [extendedReset]
  split
  · exact Finset.Subset.refl _
  · exact (extendedReset_subsample D L r s k Γ lt hm t).trans (hm t (t+1) (by omega))

def extendedRunLabels (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) (t : Nat) :=
  extendedLabels L (ContextsOf (↑(extendedReset D L r s k Γ lt t)))
    (D t) r s k Γ lt

def extendedRunRules (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) (t : Nat) :=
  ExtendedStageRules (extendedRunLabels D L r s k Γ lt t)
    (↑(allSampleFactors (D t))) (ExtendedExpr.denote L) r s

def ExtendedStabilizes (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k i : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) : Prop :=
  ∀ t ≥ i,
    extendedRunLabels D L r s k Γ lt t = extendedRunLabels D L r s k Γ lt i ∧
    extendedRunRules D L r s k Γ lt t = extendedRunRules D L r s k Γ lt i

theorem extendedRun_context_mono (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b) :
    Monotone (fun t => ContextsOf (↑(extendedReset D L r s k Γ lt t) : Set (Word α))) := by
  intro a b hab c hc
  obtain ⟨w,hw⟩ := hc
  exact ⟨w,extendedReset_monotone D L r s k Γ lt hm hab hw⟩

namespace BracketedDoubling
open Letter

/-- Stabilization of the actual run forces the exponential datum.
No assumption of fixed reset, correctness of its language, or
existence of the two expression labels is needed. -/
theorem extended_run_data_bound
    (D : Nat → Finset (Word Letter))
    (n r s k i : Nat) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (Γ : Set (ExtendedOp Letter))
    (lt : Context Letter → Context Letter → Prop) (hWF : WellFounded lt)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hne : ∀ t, (D t).Nonempty)
    (hmono : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w∈deletedLanguage (n+1), ∃ t, w∈D t)
    (hfinite : ∃ F : Finset (Word Letter), (↑F : Set (Word Letter))=deletedLanguage (n+1))
    (hstable : ExtendedStabilizes D (deletedLanguage (n+1)) r s k i Γ lt) :
    ∃ w∈D i, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  let L := deletedLanguage (n+1)
  let Dt := extendedReset D L r s k Γ lt i
  let J := fun t => ContextsOf (↑(extendedReset D L r s k Γ lt t) : Set (Word Letter))
  let E : Nat → Set (Word Letter) := fun t => ↑(allSampleFactors (D t))
  let T := fun t => extendedTestDomain (E t) s r
  let N := extendedRunLabels D L r s k Γ lt
  let X := ExtendedExpr.denote L
  have hd : (↑Dt : Set (Word Letter)) ⊆ L := fun _ hw =>
    hD i (extendedReset_subsample D L r s k Γ lt hmono i hw)
  obtain ⟨w,hw⟩ := extendedReset_nonempty D L r s k Γ lt hne i
  have hroot : (([],[]) : Context Letter)∈J i := ⟨w,by simpa using hw⟩
  obtain ⟨c,hc,he⟩ := root_context_of_sample Dt n ⟨w,hw⟩ hd
  obtain ⟨F,hF⟩ := hfinite
  obtain ⟨j,hj,hT⟩ := finiteTarget_test_covers D L F hF i r s (by omega) hmono hcover
  have hJ := extendedRun_context_mono D L r s k Γ lt hmono hj
  have atom_exists : ∀ d∈J i, ∃ A∈N i, X A=contextQuotient L d := by
    intro d h
    obtain ⟨b,hb,heq⟩ := queryRepresentative_exists L (T j) (J j) lt hWF d (hJ h)
    have hm : ExtendedExpr.atom b∈N j := ExtendedExpr.atom_mem_labels _ Γ k b hb
    have hmem : ExtendedExpr.atom b∈N i := (hstable j hj).1 ▸ hm
    rw [quotientTest_full_of_covers L _ hT b,quotientTest_full_of_covers L _ hT d] at heq
    exact ⟨ExtendedExpr.atom b,hmem,heq⟩
  obtain ⟨A,hA,hXA⟩ := atom_exists ([],[]) hroot
  obtain ⟨B,hB,hXB⟩ := atom_exists c hc
  have hclosed : GrammarClosed (ExtendedStageRules (N i) (E i) X r s) X := by
    apply (closed_iff_rules _ _).mpr
    intro C rhs hR v hv
    have hcov : ∀ B, Sum.inl B∈rhs → ∀ x∈X B, ∃ t, x∈E t := by
      intro B hb x hx
      have hg : ExtendedExpr.guarded B := (hR.1.2.1 B hb).1
      exact sampleFactors_exhaust D L hcover x (ExtendedExpr.guarded_subset_factors L B hg hx)
    have hm : Monotone E := fun a b hab => sampleFactors_monotone (hmono a b hab)
    obtain ⟨t,ht,hv'⟩ := rhs_realizes_eventually_on_rhs X E hm rhs hcov v hv i
    have htR : ExtendedStageRules (N t) (E t) X r s C rhs := by
      rw [show ExtendedStageRules (N t) (E t) X r s =
        ExtendedStageRules (N i) (E i) X r s from (hstable t ht).2]
      exact hR
    exact htR.2 hv'
  exact extended_stage_data_bound (D i) (N i) X A B n r s hr hs hA hB
    (hXA.trans (empty_root_quotient L)) (hXB.trans he) hclosed


/-- Explicit finite enumeration of the concrete target, independent
of the learner and its presentation. -/
def fullWords : Nat → Finset (Word Letter)
  | 0 => {[Letter.leaf]}
  | n+1 => ((fullWords n).image (fun x => [unaryOpen]++x++[unaryClose])) ∪
      (((fullWords n).product (fullWords n)).image (fun p => binaryWord p.1 p.2))

theorem fullWords_spec (n : Nat) (w : Word Letter) :
    w∈fullWords n ↔ w∈fullLanguage n := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      have he : w=[Letter.leaf] := by simpa [fullWords] using h
      exact ⟨Tree.leaf,he.symm⟩
    · rintro ⟨t,ht⟩
      cases t
      simpa [fullWords,Tree.serialize] using ht.symm
  | succ n ih =>
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨t,ht⟩ := (ih x).mp hx
        exact ⟨Tree.unary t,by simp only [Tree.serialize,ht]⟩
      · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        exact binaryWord_full ((ih x).mp hx) ((ih y).mp hy)
    · rintro ⟨t,ht⟩
      cases t with
      | unary t =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨t.serialize,(ih _).mpr ⟨t,rfl⟩,ht⟩)
      | binary l r =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(l.serialize,r.serialize),Finset.mem_product.mpr
            ⟨(ih _).mpr ⟨l,rfl⟩,(ih _).mpr ⟨r,rfl⟩⟩,ht⟩)

theorem deletedWords_finite (n : Nat) :
    ∃ F : Finset (Word Letter), (↑F : Set (Word Letter))=deletedLanguage n := by
  refine ⟨(fullWords n).erase (cleanWord n),?_⟩
  ext w
  simp only [Finset.mem_coe,Finset.mem_erase,fullWords_spec,deletedLanguage,
    Set.mem_diff,Set.mem_singleton_iff]
  exact and_comm

theorem extended_run_data_bound_finite
    (D : Nat → Finset (Word Letter))
    (n r s k i : Nat) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (Γ : Set (ExtendedOp Letter))
    (lt : Context Letter → Context Letter → Prop) (hWF : WellFounded lt)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hne : ∀ t, (D t).Nonempty)
    (hmono : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w∈deletedLanguage (n+1), ∃ t, w∈D t)
    (hstable : ExtendedStabilizes D (deletedLanguage (n+1)) r s k i Γ lt) :
    ∃ w∈D i, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q :=
  extended_run_data_bound D n r s k i hr hs Γ lt hWF hD hne hmono hcover
    (deletedWords_finite (n+1)) hstable

end BracketedDoubling

end KuriyamaMathlib
