import P13.CappedWitnessSamples
import P13.CappedMeteredLearner

/-! End-to-end fixed-cap corollary for the revised paper. The measured
runner and the small characteristic sample apply to one and the same
native enlarged-data operator and the same fixed normal range. -/
namespace P13.FixedCapRevised

open P11.FixedTyping P13.Lower P13.Collect P13.TupleContext P13.Completion
open P13.MCFG.TupleLearning.NativeLearner P13.MCFG.TupleLearning.Candidates
open P13.Collect.ShapeRecognizer
open P13.NativeCappedOperator P13.CappedMeteredLearner
open P13.MCFG.CappedWitnessDomains
variable {A S : Type} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S]
variable {f h : ℕ}
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList = v.toList) FreeMonoid.toList.injective.eq_iff

theorem fixed_cap_exact (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hf : 0 < f) (hfh : f ≤ h) (hTwo : 2 ≤ h) (cap : ℕ) (hCap : 1 ≤ cap)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (allowance : ℕ) :
    let c := blockLength A S
    let k := Fintype.card A^c
    let bases := shapeBlocks alphabet c k
    ∃ (Reg : RegularExpression A) (C D : ℕ),
      OperatorTexts.Valid (cappedCode bases Reg alphabet hf s cap) codeLanguage {L | SubUpTo s L h} ∧
      (∀ K w, (fixedRun s allowance alphabet hf cap K w).value =
          cappedAccepts bases Reg alphabet hf s cap K.toFinset w ∧
        (fixedRun s allowance alphabet hf cap K w).steps ≤
          fixedBudget s allowance f cap alphabet (mass K) w.length) ∧
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ) (e : Bool),
        Admitted s G τ f h → G.RuleRankLE cap →
        ∃ F : Finset (Word A),
          let g := (f+5)*G.g
          let n := 2*τ+max 1 cap*(C*(g+τ+1)^D)
          OperatorTexts.Characteristic (cappedCode bases Reg alphabet hf s cap) codeLanguage
            (withEmpty G.lang e) F ∧
          (∀ w ∈ F, w.toList ∈ Reg.matches' ∧ w.length ≤ n) ∧
          F.card ≤ ordinaryCountConstant S f cap*g+1 ∧
          (∑ w∈F, (w.length+1)) ≤ (ordinaryCountConstant S f cap*g+1)*(n+1) := by
  let c := blockLength A S
  let k := Fintype.card A^c
  obtain ⟨Reg,hReg⟩ := one_power_regular (A:=A) c k
  have fit (w : Word A) (hw : w.toList ∈ Reg.matches') :
      Fits (shapeBlocks alphabet c k) w := shapeBlocks_cover alphabet all ((hReg w).mp hw)
  have range : InNormalRange s {w : Word A | w.toList ∈ Reg.matches'} :=
    fun w => (hReg _).mpr (normalize_one_power s w)
  obtain ⟨C,D,hS⟩ := fixed_cap_samples_on_range s onto hf hfh hTwo cap hCap alphabet all Reg _ fit range
  exact ⟨Reg,C,D,cappedCode_valid _ _ _ hf s cap hfh hTwo,
    fun K w => ⟨fixedRun_exact s allowance alphabet all hf cap K w Reg hReg,
      fixedRun_steps s allowance alphabet hf cap K w⟩,hS⟩

end P13.FixedCapRevised
