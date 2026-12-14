import P13.OneSidedInclusion

/-! Uniform positive evidence statements on actual arbitrary
presentations, not just existence of representatives or of a sparse
preimage. Choose one executable reduced compiler for the whole class. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.TupleContext P13.Completion P13.Collect
open P13.MCFG.TupleLearning.NativeLearner P13.Comparison

variable {A : Type} {S : Type*} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {f h : ℕ}

theorem comparisonBudget_monomial (c D g T : ℕ) :
    comparisonBound c D g T+1≤(3+14*c*14^D)*(g+T+1)^(D+1) := by
  let B := g+T+1
  have hB : 0<B := by dsimp [B]; omega
  have hB1 : B≤B^(D+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB (show 1≤D+1 by omega)
  have hScale : 14*g+T+1≤14*B := by dsimp [B]; omega
  have hPow : (14*g+T+1)^D≤14^D*B^D := (Nat.pow_le_pow_left hScale _).trans_eq (mul_pow 14 B D)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show g≤B by dsimp [B]; omega))
    (Nat.mul_le_mul_left c hPow)
  have hPoly : 14*g*(c*(14*g+T+1)^D)≤(14*c*14^D)*B^(D+1) := by
    refine hm.trans_eq ?_
    rw [pow_succ]
    ac_rfl
  have hT : 2*T+1≤3*B^(D+1) := by
    have hB' : T+1≤B := by dsimp [B]; omega
    have hT := hB'.trans hB1
    omega
  change 2*T+14*g*(c*(14*g+T+1)^D)+1≤(3+14*c*14^D)*B^(D+1)
  rw [Nat.add_mul]
  have he := Nat.add_le_add hT hPoly
  omega

theorem two_hole_native_samples (s : PosWord A →ₙ* S) (hf : 0<f) (hfh : f≤h)
    (hTwo : 2≤h) (onto : Function.Surjective s) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)) (c d : ℕ),
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool),
        Admitted s G T f h →
        ∃ F : Finset (Word A),
          OperatorTexts.Characteristic (reducedCode bs Reg hf s none) codeLanguage (withEmpty G.lang e) F ∧
          (∑ w∈F,(w.length+1))≤c*(G.g+T+1)^d := by
  obtain ⟨Reg,bs,c,D,g,k,_,hSamples⟩ := reduced_general_samples s hf hfh hTwo onto
  refine ⟨Reg,bs,g*(3+14*c*14^D)^(k+1),(D+1)*(k+1),?_⟩
  intro N _ G T e hAdm
  obtain ⟨F,hChar,_,_,hCost⟩ := hSamples G T G.g e none hAdm (target_rank_le_size G)
    (fun _ h => Option.noConfusion h)
  refine ⟨F,hChar,hCost.trans ?_⟩
  have hP := Nat.pow_le_pow_left (comparisonBudget_monomial c D G.g T) (k+1)
  change g*(comparisonBound c D G.g T+1)^(k+1)≤_
  refine (Nat.mul_le_mul_left g hP).trans_eq ?_
  rw [mul_pow,←pow_mul]
  ac_rfl

end P13.MCFG.SparseConversion
