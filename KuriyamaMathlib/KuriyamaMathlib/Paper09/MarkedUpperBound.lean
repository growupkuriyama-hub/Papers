import KuriyamaMathlib.Families.MarkedCFG
import KuriyamaMathlib.Paper09

/-! Strong one-frame upper bound for the exact marked grammar H_n.
The finite grammar rule count is a separate enumerative proof. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter

theorem markRules_typed (n : Nat) :
    RuleFiberConsistent (markRules n) markObs (fun A => some A.2) := by
  apply ruleFiberConsistent_of_types (markRules n) markObs (fun A => some A.2)
    none markMul rfl markObs_append
  intro A rhs hr
  rcases hr with ⟨_,hb,rfl⟩ | ⟨B,_,hb,rfl⟩ | ⟨B,C,_,_,hb,rfl⟩
  · simp [hb,rhsType,markObs,markMul,hasMark,markLetter]
  · simp [hb,rhsType,markObs,markMul,hasMark,markLetter]
  · simp [hb,rhsType,markObs,markMul,hasMark,markLetter]

theorem markedGrammar_frame (k : Nat) (A : MarkNT (k+1)) :
    LeastClosedLanguage (markRules (k+1)) A =
      exemplars (deletedLanguage (k+1)) {unaryFrame (k+1-markLevel A)} ∩
        fiber markObs (some A.2) := by
  rw [markRules_yield,markFamily_eq_fiber]
  have hle := markLevel_le A
  by_cases he : markLevel A = k+1
  · have hb : A.2 = true := by
      cases h : A.2 with
      | true => rfl
      | false =>
        have hh := markLevel_unmarked_lt A h
        omega
    rw [he, Nat.sub_self, deletedLanguage_root_frame, hb, marked_fiber]
    apply Set.Subset.antisymm
    · exact fun _ hw => ⟨hw, by
        have h := hw
        rw [← marked_fiber] at h
        exact h.2⟩
    · exact fun _ hw => hw.1
  · have hlt : markLevel A < k+1 := by omega
    let d := k+1-markLevel A-1
    have hsub : k+1-markLevel A = d+1 := by dsimp [d]; omega
    have hsum : markLevel A+(d+1)=k+1 := by omega
    have hframe := deletedLanguage_inner_frame (markLevel A) d
    rw [hsum] at hframe
    rw [hsub,hframe]

theorem markedGrammar_strong_one_frame (k : Nat) (A : MarkNT (k+1)) :
    TypedFrameGenerated (grammarLanguage (markRules (k+1)) {markedStart k})
      (LeastClosedLanguage (markRules (k+1)) A) markObs (some A.2) 1 := by
  rw [markRules_initial_language]
  refine ⟨{unaryFrame (k+1-markLevel A)},by simp,?_⟩
  simpa only [Finset.coe_singleton] using markedGrammar_frame k A

theorem markedGrammar_frame_length (k : Nat) (A : MarkNT (k+1)) :
    (unaryFrame (k+1-markLevel A)).1.length +
      (unaryFrame (k+1-markLevel A)).2.length ≤ 2*(k+1) := by
  rw [unaryFrame_length]
  exact Nat.mul_le_mul_left 2 (Nat.sub_le _ _)

end KuriyamaMathlib.BracketedDoubling
