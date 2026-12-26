import P13.EditionDec24
import P13.PathSlot
import P13.RuntimePolynomial

/-! The fixed parameters and four equivalences of the December 26 edition.
No auxiliary family of regular tests occurs in the statement. -/
namespace P13.EditionDec26
open P11 P11.FixedTyping P13.Observation P13.MainEvidence

variable {A S : Type} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]

theorem theorem_2_6 [Nonempty S] [Encodable (Word A)]
    (I : MinimalIdeal S) (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0 < f) (hfh : f ≤ h) (onto : Function.Surjective s) :
    let F := 2 ≤ h ∨ FibreCondition I s
    (RepBound s f h ↔ F) ∧ (CharBound s f h ↔ F) ∧
      (LockBound s f h ↔ F) ∧ (ForceBound s f h ↔ F) := by
  have bridge : (2 ≤ h ∨ RestrictedFibreCondition Set.univ s) ↔
      (2 ≤ h ∨ FibreCondition I s) := or_congr Iff.rfl (all_tests_iff_paper11 I s)
  obtain ⟨a,b,c,d⟩ := evidence_boundary s hf hfh onto
  exact ⟨a.trans bridge,b.trans bridge,c.trans bridge,d.trans bridge⟩


open P13.MCFG P13.MCFG.TupleLearning P13.MCFG.TupleLearning.NativeLearner
open P13.MCFG.TupleLearning.Candidates
local instance decWord : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [Fintype S] in
/-- Both equalities of Lemma 3.2, including empty data and the empty word.
The effective rank cap for the uncapped grammar is the longest datum. -/
theorem lemma_3_2 (s : PosWord A →ₙ* S) (K : Finset (Word A)) {c : ℕ} (hc : 2≤c) :
    {w | WordOperator.Generates s K w} = codeLanguage (ordinaryCode (f:=1) (by decide) s c K) ∧
    codeLanguage (ordinaryCode (f:=1) (by decide) s c K) =
      codeLanguage (ordinaryCode (f:=1) (by decide) s (K.sup FreeMonoid.length) K) := by
  have eq : {w | WordOperator.Generates s K w} =
      codeLanguage (ordinaryCode (f:=1) (by decide) s c K) :=
    Set.ext fun w => WordOperator.word_iff_native hc w
  refine ⟨eq,eq.symm.trans (Set.ext fun w => ?_)⟩
  exact (WordOperator.word_iff_uncapped w).trans
    ((ordinary_printed_uncapped_iff (f:=1) (by decide) s K w).symm.trans
      (ordinaryCode_correct (by decide) s _ K w))

end P13.EditionDec26
