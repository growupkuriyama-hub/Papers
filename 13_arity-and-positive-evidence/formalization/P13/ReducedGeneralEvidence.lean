import P13.SparseReverseReplay
import P13.SparseMarkedThickness
import P13.ReducedCoverCertificate

/-! The arbitrary-rank positive sample theorem for the two-hole
branch. The sparse grammar is only a proof device: neither its
size nor thickness is an input to the actual learner. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.TupleContext P13.Completion P13.Collect
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} {S : Type*} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]
variable {N : Type} [Fintype N] {f h : ℕ} {s : PosWord A →ₙ* S}

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] [Fintype N] in
theorem sparse_admitted (G : CountedMCFG A N) {τ : ℕ} (hf : 0<f)
    (hAdm : Admitted s G τ f h) : Admitted s (counted G) τ f h := by
  refine ⟨counted_good G hAdm.1,fan_le G hAdm.2.1 hf,counted_all G hAdm.2.2.1,
    hAdm.2.2.2.1,sparse_thickness G hAdm.2.2.2.2.1,?_⟩
  rw [sparse_language_equal]
  exact hAdm.2.2.2.2.2

omit [Fintype A] [DecidableEq A] [Semigroup S] [DecidableEq S] in
theorem count_constant_monotone (f : ℕ) :
    Monotone (ordinaryCountConstant S f) := by
  intro r R h
  unfold ordinaryCountConstant
  exact Nat.add_le_add_left (Nat.pow_le_pow_right
    (show 0<max 1 (Fintype.card S) by omega) (Nat.mul_le_mul_left f h)) _

theorem reduced_general_samples (s : PosWord A →ₙ* S) (hf : 0<f) (hfh : f≤h)
    (hTwo : 2≤h) (onto : Function.Surjective s) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)) (c D growth k : ℕ),
      (∀ w : Word A, w.toList∈Reg.matches' → Fits bs w) ∧
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ r : ℕ) (e : Bool) (cap : Option ℕ),
        Admitted s G τ f h → G.RuleRankLE r →
        (∀ R, cap=some R → max 2 (r+f*r+f)≤R) →
        ∃ F : Finset (Word A),
          let n := 2*τ+(14*G.g)*(c*(14*G.g+τ+1)^D)
          OperatorTexts.Characteristic (reducedCode bs Reg hf s cap) codeLanguage (withEmpty G.lang e) F ∧
          (∀ w∈F, w.length≤n ∧ w.toList∈Reg.matches') ∧
          F.card≤min (ordinaryCountConstant S f (max 2 (r+f*r+f))*(14*G.g)+1) (growth*(n+1)^k) ∧
          (∑ w∈F,(w.length+1))≤growth*(n+1)^(k+1) := by
  obtain ⟨Reg,bs,c,D,growth,k,hCover,hSparse⟩ := reduced_sparse_samples_cover s hf hfh hTwo onto
  refine ⟨Reg,bs,c,D,growth,k,hCover,?_⟩
  intro N _ G τ r e cap hAdm hR hCap
  let GS := counted G
  let R := max 2 (r+f*r+f)
  let r' := min GS.g R
  have hS : GS.RuleRankLE R := counted_rank G hAdm.2.1 hR
  have hr' : GS.RuleRankLE r' := by
    intro X q hq
    have hRankG : GS.RuleRankLE GS.g := target_rank_le_size (N:=Label G) GS
    exact le_min (hRankG X q hq) (hS X q hq)
  have hrCap : ∀ R', cap=some R' → GS.RuleRankLE R' :=
    fun R' hR' X q hq => (hS X q hq).trans (hCap R' hR')
  obtain ⟨F,hChar,hLen,hCard,hCost⟩ := hSparse (N:=Label G) GS τ r' e cap
    (sparse_admitted G hf hAdm) hr' hrCap (sparse G)
  have hSize : GS.g≤14*G.g := sparse_counted_size G
  have hG1 : 1≤G.g := le_max_left ..
  have hNew : max 1 r'≤14*G.g := max_le_iff.mpr ⟨by omega,(min_le_left ..).trans hSize⟩
  let n := 2*τ+(14*G.g)*(c*(14*G.g+τ+1)^D)
  have hSmall : 2*τ+max 1 r'*(c*(GS.g+τ+1)^D)≤n := by
    have hX : (GS.g+τ+1)^D≤(14*G.g+τ+1)^D := Nat.pow_le_pow_left (by omega) D
    exact Nat.add_le_add_left (Nat.mul_le_mul hNew (Nat.mul_le_mul_left c hX)) _
  have hCount : ordinaryCountConstant S f r' ≤ ordinaryCountConstant S f R :=
    count_constant_monotone (S:=S) f (min_le_right ..)
  rw [sparse_language_equal G] at hChar
  refine ⟨F,hChar,fun w hw => ⟨(hLen w hw).1.trans hSmall,(hLen w hw).2⟩,?_,?_⟩
  · apply le_min
    · exact (hCard.trans (min_le_left ..)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul hCount hSize) _)
    · exact (hCard.trans (min_le_right ..)).trans
        (Nat.mul_le_mul_left growth (Nat.pow_le_pow_left (Nat.add_le_add_right hSmall 1) k))
  · exact hCost.trans (Nat.mul_le_mul_left growth (Nat.pow_le_pow_left (Nat.add_le_add_right hSmall 1) (k+1)))

end P13.MCFG.SparseConversion
