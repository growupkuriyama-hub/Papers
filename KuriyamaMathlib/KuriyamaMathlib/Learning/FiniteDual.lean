import KuriyamaMathlib.CFG.SupportRestriction
import KuriyamaMathlib.CFG.BoundedLists
import KuriyamaMathlib.Learning.DualCandidates
import KuriyamaMathlib.Learning.SampleFactors

/-! The finite nonterminal type underlying a dual candidate grammar.
The ambient-label semantics used for the reset recurrence has
exactly the same yields and SPP after restriction to allowed labels. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u z
variable {α : Type u} {M : Type z} [DecidableEq α]

abbrev DualNT (D : Finset (Word α)) (k : Nat) (M : Type z) :=
  SupportedNT (dualLabelAllowed (↑D : Set (Word α)) k : DualLabel α M → Prop)

noncomputable def contextCover [Fintype α] (D : Finset (Word α)) : Finset (Context α) :=
  (boundedLists (sampleSize D)).product (boundedLists (sampleSize D))

theorem contextCover_covers [Fintype α] (D : Finset (Word α))
    (c : Context α) (hc : c ∈ ContextsOf (↑D : Set (Word α))) :
    c ∈ contextCover D := by
  obtain ⟨w,hw⟩ := hc
  have h := sample_word_charge D (c.1++w++c.2) hw
  simp only [List.length_append] at h
  exact Finset.mem_product.mpr ⟨(boundedLists_mem _ _).mpr (by omega),
    (boundedLists_mem _ _).mpr (by omega)⟩

noncomputable instance dualNTFintype [Fintype α] [Fintype M]
    (D : Finset (Word α)) (k : Nat) : Fintype (DualNT D k M) := by
  classical
  let f : DualNT D k M → {C // C ∈ (contextCover D).powerset} × M :=
    fun A => (⟨A.val.1,Finset.mem_powerset.mpr
      (fun c hc => contextCover_covers D c (A.property.2.2 hc))⟩,A.val.2)
  apply Fintype.ofInjective f
  intro A B he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun p : {C // C ∈ (contextCover D).powerset} × M => p.1.val) he
  · exact congrArg (fun p : {C // C ∈ (contextCover D).powerset} × M => p.2) he

def finiteDualRules (D : Finset (Word α)) (E L : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M) : MixedRules (DualNT D k M) α :=
  supportRules (DualStageRules (↑D) E L r k obs e mul) (dualLabelAllowed (↑D) k)

def finiteDualInitial (D : Finset (Word α)) (E L : Set (Word α)) (k : Nat)
    (obs : Word α → M) : Set (DualNT D k M) :=
  supportInitial (dualStageInitial (↑D) E L k obs) (dualLabelAllowed (↑D) k)

theorem finiteDual_yield (D : Finset (Word α)) (E L : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M) (A : DualNT D k M) :
    LeastClosedLanguage (finiteDualRules D E L r k obs e mul) A =
    LeastClosedLanguage (DualStageRules (↑D) E L r k obs e mul) A.val :=
  support_yield _ _ (fun _ _ hr => hr.1.1) A

theorem finiteDual_language (D : Finset (Word α)) (E L : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M) :
    grammarLanguage (finiteDualRules D E L r k obs e mul) (finiteDualInitial D E L k obs) =
    grammarLanguage (DualStageRules (↑D) E L r k obs e mul) (dualStageInitial (↑D) E L k obs) :=
  support_language _ _ _ (fun _ _ hr => hr.1.1) (fun _ h => h.1)

theorem finiteDual_spp (D : Finset (Word α)) (E L : Set (Word α)) (r k : Nat)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (h : SoundPrefixedPoint (DualStageRules (↑D) E L r k obs e mul)
      (dualStageInitial (↑D) E L k obs) (dualCategory L obs)) :
    SoundPrefixedPoint (finiteDualRules D E L r k obs e mul)
      (finiteDualInitial D E L k obs) (fun A => dualCategory L obs A.val) :=
  support_spp _ _ _ (fun _ _ hr => hr.1.1) (fun _ h => h.1) _ h

end KuriyamaMathlib
