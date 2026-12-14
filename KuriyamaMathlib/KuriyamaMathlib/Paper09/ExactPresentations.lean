import KuriyamaMathlib.Paper09.MarkedPresentation
import KuriyamaMathlib.Paper09.MarkedKernelUpperBound
import KuriyamaMathlib.Paper09.TotalKernelLength
import KuriyamaMathlib.Families.FrameRuleCount

/-! Explicit total-length upper bound and the exact semigroup kernel
presentation of H_n. Counts include the manuscript's +1 per item. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open scoped BigOperators
universe u v
variable {α : Type u} {N : Type v}

def frameLength [Fintype N] (C : N → Finset (Context α)) : Nat :=
  ∑ A : N, ∑ c ∈ C A, (c.1.length + c.2.length + 1)

namespace BracketedDoubling

def markedFrames (k : Nat) (A : MarkNT (k+1)) : Finset (Context Letter) :=
  {unaryFrame (k+1-markLevel A)}

theorem markedFrames_semantics (k : Nat) (A : MarkNT (k+1)) :
    LeastClosedLanguage (markRules (k+1)) A =
      exemplars (grammarLanguage (markRules (k+1)) {markedStart k})
        (↑(markedFrames k A) : Set (Context Letter)) ∩
        fiber markTyping.eval (some (valueOfMark A.2)) := by
  rw [markRules_initial_language,markTyping_fiber]
  simpa only [markedFrames,Finset.coe_singleton] using markedGrammar_frame k A

theorem markedGrammar_production_length (k : Nat) :
    productionLength (markProductions k) ≤ 5*(6*(k+1)-4) := by
  unfold productionLength
  calc
    _ ≤ ∑ p ∈ markProductions k, (5 : Nat) := by
      apply Finset.sum_le_sum
      intro p hp
      have h := markRules_rhs_bound (k+1) p.1 p.2 (markProductions_sound k p hp)
      omega
    _ = _ := by simp [markProductions_card,Nat.mul_comm]

theorem markedGrammar_frame_total (k : Nat) :
    frameLength (markedFrames k) ≤ 2*(k+1)*(2*(k+1)+1) := by
  unfold frameLength
  calc
    _ ≤ ∑ A : MarkNT (k+1), (2*(k+1)+1) := by
      apply Finset.sum_le_sum
      intro A _
      simp only [markedFrames,Finset.sum_singleton]
      have h := markedGrammar_frame_length k A
      omega
    _ = _ := by simp [Nat.mul_comm]

theorem markedGrammar_total_upper (k : Nat) :
    productionLength (markProductions k) + frameLength (markedFrames k) ≤
      5*(6*(k+1)-4) + 2*(k+1)*(2*(k+1)+1) :=
  Nat.add_le_add (markedGrammar_production_length k) (markedGrammar_frame_total k)

theorem markedGrammar_semigroup_strong_one_kernel (k : Nat) (A : MarkNT (k+1)) :
    TypedKernelGenerated (grammarLanguage (markRules (k+1)) {markedStart k})
      (LeastClosedLanguage (markRules (k+1)) A)
      markTyping.eval (some (valueOfMark A.2)) 1 := by
  obtain ⟨K,hK,hHom,he⟩ := markedGrammar_strong_one_kernel k A
  refine ⟨K,hK,?_,?_⟩
  · rw [markTyping_fiber]
    exact hHom
  · unfold typedClosure at *
    rw [markTyping_fiber]
    exact he

theorem markedGrammar_kernel_length_attained (k : Nat) :
    ∃ A : MarkNT (k+1),
      (markKernelWord A).length = max (3*2^k-2) (2*(k+1)+1) := by
  by_cases h : 3*2^k-2 ≤ 2*(k+1)+1
  · refine ⟨markedStart k,?_⟩
    rw [max_eq_right h]
    simp [markKernelWord,markedStart,markLevel,unaryWord_length]
  · refine ⟨(Fin.last k,false),?_⟩
    rw [max_eq_left (by omega)]
    simp [markKernelWord,markLevel,cleanWord_length]

theorem frameGrammar_presentation (k : Nat) :
    grammarLanguage (frameRules k) {none} = deletedLanguage (k+1) ∧
    Fintype.card (FrameNT k) = k+2 ∧
    (frameProductions k).card = 2^(k+1)+2*(k+1)-2 ∧
    (∀ A rhs, (A,rhs) ∈ frameProductions k ↔ frameRules k A rhs) ∧
    (∀ A rhs, frameRules k A rhs → rhs.length ≤ 3*(k+1)) ∧
    (∃ A rhs, frameRules k A rhs ∧ rhs.length = 3*(k+1)) ∧
    (∀ A : FrameNT k, ∃ c : Context Letter,
      LeastClosedLanguage (frameRules k) A =
        exemplars (grammarLanguage (frameRules k) {none}) {c} ∧
      c.1.length+c.2.length ≤ 2*(k+1)) :=
  ⟨frameRules_initial_language k,frameNT_card k,frameProductions_card k,
    frameProductions_iff k,frameRules_exact_rhs_bound k,frameRules_rhs_attained k,
    frameRules_singleton_frame k⟩

end BracketedDoubling
end KuriyamaMathlib
