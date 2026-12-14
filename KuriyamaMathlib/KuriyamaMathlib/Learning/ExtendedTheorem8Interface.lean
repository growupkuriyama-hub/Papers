import KuriyamaMathlib.Learning.ExtendedNormalizedSPP
import KuriyamaMathlib.Learning.ExtendedFiniteConvergence
import KuriyamaMathlib.Families.MarkedRuleCount

/-! Explicit hypotheses for the application of Kanazawa (2023),
Theorem 8, to H_n. The general published convergence theorem is
not introduced as a Lean axiom. This module certifies its concrete
presentation hypotheses and the source's distinguished start atom. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
open ExtendedExpr

theorem markedRules_bounded_blocks (n : Nat) (r s : Nat)
    (hr : 2 ≤ r) (hs : 1 ≤ s) (A : MarkNT n) (rhs : List (MixedSymbol (MarkNT n) Letter))
    (h : markRules n A rhs) :
    ExtendedCandidate (Set.univ : Set (MarkNT n)) r s A rhs := by
  refine ⟨by simp,fun _ _ => by simp,?_⟩
  rcases h with ⟨_,_,rfl⟩ | ⟨B,_,_,rfl⟩ | ⟨B,C,_,_,_,rfl⟩
  · refine ⟨[],[Letter.leaf],by simp,rfl,?_⟩
    intro w hw
    have he : w=[Letter.leaf] := by simpa [terminalBlocks] using hw
    rw [he]
    exact hs
  · refine ⟨[([unaryOpen],B)],[unaryClose],by simpa using (by omega : 1≤r),rfl,?_⟩
    intro w hw
    simp [terminalBlocks] at hw
    rcases hw with rfl | rfl <;> simpa using hs
  · refine ⟨[([binaryOpen],B),([],C)],[binaryClose],by simpa using hr,rfl,?_⟩
    intro w hw
    simp [terminalBlocks] at hw
    rcases hw with rfl | rfl | rfl <;> simp_all

def sourceMarkedExpr (binaryFirst : Bool) (k : Nat) (A : MarkNT (k+1)) :
    ExtendedExpr Letter :=
  if A=markedStart k then .atom ([],[]) else normalizedMarkedExpr binaryFirst A

theorem sourceMarkedExpr_start (binaryFirst : Bool) (k : Nat) :
    sourceMarkedExpr binaryFirst k (markedStart k)=.atom ([],[]) := by
  simp [sourceMarkedExpr]

theorem sourceMarkedExpr_denote (binaryFirst : Bool) (k : Nat) (hk : 1 ≤ k)
    (A : MarkNT (k+1)) :
    denote (deletedLanguage (k+1)) (sourceMarkedExpr binaryFirst k A)=
      denote (deletedLanguage (k+1)) (normalizedMarkedExpr binaryFirst A) := by
  by_cases he : A=markedStart k
  · subst A
    rw [sourceMarkedExpr_start,empty_context_atom_denote,
      normalizedMarkedExpr_denote binaryFirst k hk,markedExpr_denote,markedGrammar_kernel_closure]
    simp [markedStart,markedStart_level,markLevel]
  · simp [sourceMarkedExpr,he]

theorem sourceMarkedExpr_spp (binaryFirst : Bool) (k : Nat) (hk : 1 ≤ k) :
    SoundPrefixedPoint (markRules (k+1)) {markedStart k}
      (fun A => denote (deletedLanguage (k+1)) (sourceMarkedExpr binaryFirst k A)) := by
  have he : (fun A : MarkNT (k+1) =>
      denote (deletedLanguage (k+1)) (sourceMarkedExpr binaryFirst k A)) =
      (fun A => denote (deletedLanguage (k+1)) (normalizedMarkedExpr binaryFirst A)) := by
    funext A
    exact sourceMarkedExpr_denote binaryFirst k hk A
  rw [he]
  exact normalizedMarkedExpr_spp binaryFirst k hk

/-- Concrete hypothesis package for Theorem 8 and its normalized
initial-data discussion, with the source's start atom made explicit. -/
theorem extended_theorem8_hypotheses (binaryFirst : Bool) (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (horder : if binaryFirst then ¬ lt unaryOpen binaryOpen else ¬ lt binaryOpen unaryOpen)
    (k : Nat) (hk : 1 ≤ k) (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter∈Γ) (hcompl : ExtendedOp.compl∈Γ)
    (hempty : ExtendedOp.empty∈Γ) (hconcat : ExtendedOp.concat∈Γ)
    (hletter : ExtendedOp.letter unaryOpen∈Γ) (b r s : Nat)
    (hb : 8 ≤ b) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ∃ d∈deletedLanguage (k+1), d.length≤(k+2)^2 ∧
      grammarLanguage (markRules (k+1)) {markedStart k}=deletedLanguage (k+1) ∧
      SoundPrefixedPoint (markRules (k+1)) {markedStart k}
        (fun A => denote (deletedLanguage (k+1)) (sourceMarkedExpr binaryFirst k A)) ∧
      sourceMarkedExpr binaryFirst k (markedStart k)=.atom ([],[]) ∧
      (∀ A rhs, markRules (k+1) A rhs →
        ExtendedCandidate (Set.univ : Set (MarkNT (k+1))) r s A rhs) ∧
      ∀ A : MarkNT (k+1),
        sourceMarkedExpr binaryFirst k A∈labels (ContextsOf ({d} : Set (Word Letter))) Γ b ∧
        globallyMinimalAtom (deletedLanguage (k+1)) lt (normalizedFrame binaryFirst (k+1) (markLevel A)) := by
  obtain ⟨d,hd,hlen,_,hlabels⟩ := normalized_expression_presentation binaryFirst lt hirr horder
    k hk Γ hinter hcompl hempty hconcat hletter b hb
  refine ⟨d,hd,hlen,markRules_initial_language k,sourceMarkedExpr_spp binaryFirst k hk,
    sourceMarkedExpr_start binaryFirst k,markedRules_bounded_blocks _ r s hr hs,?_⟩
  intro A
  refine ⟨?_,(hlabels A).2⟩
  by_cases he : A=markedStart k
  · subst A
    rw [sourceMarkedExpr_start]
    apply atom_mem_labels
    exact ⟨d,by simp⟩
  · simpa [sourceMarkedExpr,he] using (hlabels A).1

end KuriyamaMathlib.BracketedDoubling
