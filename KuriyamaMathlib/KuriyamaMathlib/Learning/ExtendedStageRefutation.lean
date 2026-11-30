import KuriyamaMathlib.Learning.ExtendedQueryRepresentatives
import KuriyamaMathlib.Learning.DualStageBound

/-! Algorithm 3's exact P^{r,s} rule test, parameterized by the
expression labels and their denotations. Unlike Algorithm 1 it does
not require the terminal blocks to have occurred in the reset data.
Expression enumeration and the reset recurrence remain separate. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

def ExtendedCandidate (labels : Set N) (r s : Nat)
    (A : N) (rhs : List (MixedSymbol N α)) : Prop :=
  A∈labels ∧ (∀ B, Sum.inl B∈rhs → B∈labels) ∧
    ∃ parts : List (Word α × N), ∃ last : Word α,
      parts.length ≤ r ∧ rhs=tupleRhs parts last ∧
      ∀ w∈terminalBlocks parts last, w.length ≤ s

def ExtendedStageRules (labels : Set N) (E : Set (Word α))
    (X : N → Set (Word α)) (r s : Nat) : MixedRules N α :=
  fun A rhs => ExtendedCandidate labels r s A rhs ∧
    rhsSet (fun B => E ∩ X B) rhs ⊆ X A

theorem extended_stable_closed (labels : Nat → Set N)
    (E : Nat → Set (Word α)) (X : N → Set (Word α))
    (r s i : Nat) (hmono : Monotone E)
    (hcover : ∀ A w, w∈X A → ∃ t, w∈E t)
    (hstable : ∀ t≥i, ExtendedStageRules (labels t) (E t) X r s =
      ExtendedStageRules (labels i) (E i) X r s) :
    GrammarClosed (ExtendedStageRules (labels i) (E i) X r s) X := by
  apply (closed_iff_rules _ _).mpr
  intro A rhs hr w hw
  obtain ⟨t,ht,hh⟩ := rhs_realizes_eventually X E hmono hcover rhs w hw i
  have hrt : ExtendedStageRules (labels t) (E t) X r s A rhs := by
    rw [hstable t ht]
    exact hr
  exact hrt.2 hh

namespace BracketedDoubling
open Letter

def extendedBinaryRhs (B : N) : List (MixedSymbol N Letter) :=
  [Sum.inr binaryOpen,Sum.inl B,Sum.inl B,Sum.inr binaryClose]

theorem extendedBinary_candidate (labels : Set N) (r s : Nat) (A B : N)
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hA : A∈labels) (hB : B∈labels) :
    ExtendedCandidate labels r s A (extendedBinaryRhs B) := by
  refine ⟨hA,?_,⟨[([binaryOpen],B),([],B)],[binaryClose],hr,rfl,?_⟩⟩
  · intro C hC
    have he : C=B := by simpa [extendedBinaryRhs] using hC
    simpa [he] using hB
  · intro w hw
    simp [terminalBlocks] at hw
    rcases hw with rfl | rfl | rfl <;> simp_all

/-- The local exponential data obstruction does not depend on the
other available operations in the expression grammar. -/
theorem extended_stage_data_bound (D : Finset (Word Letter))
    (labels : Set N) (X : N → Set (Word Letter)) (A B : N)
    (n r s : Nat) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hA : A∈labels) (hB : B∈labels)
    (hXA : X A=deletedLanguage (n+1)) (hXB : X B=fullLanguage n)
    (hclosed : GrammarClosed
      (ExtendedStageRules labels (↑(allSampleFactors D)) X r s) X) :
    ∃ w∈D, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  have hc := extendedBinary_candidate labels r s A B hr hs hA hB
  apply dual_untyped_data_of_rejection D n
  by_contra hnone
  have htest : rhsSet (fun C => (↑(allSampleFactors D) : Set (Word Letter)) ∩ X C)
      (extendedBinaryRhs B) ⊆ X A := by
    intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := (dualBinary_realizes _ B B w).mp hw
    rw [hXB] at hx hy
    rw [hXA]
    by_contra hbad
    exact hnone ⟨x,hx,y,hy,hbad⟩
  have hrule : ExtendedStageRules labels (↑(allSampleFactors D)) X r s
      A (extendedBinaryRhs B) := ⟨hc,htest⟩
  have hreal : RhsRealizes X (extendedBinaryRhs B)
      (binaryWord (cleanWord n) (cleanWord n)) :=
    (dualBinary_realizes X B B _).mpr
      ⟨cleanWord n,hXB.symm ▸ cleanWord_mem n,cleanWord n,hXB.symm ▸ cleanWord_mem n,rfl⟩
  have hbad := (closed_iff_rules _ _).mp hclosed A _ hrule _ hreal
  rw [hXA,binaryWord_deleted_iff (cleanWord_mem n) (cleanWord_mem n)] at hbad
  simp at hbad

end BracketedDoubling
end KuriyamaMathlib
