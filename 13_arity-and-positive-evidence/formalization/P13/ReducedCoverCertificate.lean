import P13.NativeReducedCharacter

/-! Pick the bounded product and the regular filter together, and
expose the compatibility witness to the comparison procedures. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext P13.Collect P13.Completion

variable {A S : Type*} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {f h : ℕ}
local instance coverWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

theorem reduced_sparse_samples_cover (s : PosWord A →ₙ* S) (hf : 0<f) (hfh : f≤h)
    (hTwo : 2≤h) (onto : Function.Surjective s) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)) (c D growth k : ℕ),
      (∀ w : Word A, w.toList∈Reg.matches' → Fits bs w) ∧
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ r : ℕ) (e : Bool) (cap : Option ℕ),
        Admitted s G τ f h → G.RuleRankLE r →
        (∀ R, cap=some R → G.RuleRankLE R) →
        (∀ X (q : Shape A N G.grammar.fan X), q∈G.grammar.rules X → SparseRule q.template) →
        ∃ F : Finset (Word A),
          let n := 2*τ+max 1 r*(c*(G.g+τ+1)^D)
          OperatorTexts.Characteristic (reducedCode bs Reg hf s cap) codeLanguage (withEmpty G.lang e) F ∧
          (∀ w∈F, w.length≤n ∧ w.toList∈Reg.matches') ∧
          F.card≤min (ordinaryCountConstant S f r*G.g+1) (growth*(n+1)^k) ∧
          (∑ w∈F,(w.length+1))≤growth*(n+1)^(k+1) := by
  obtain ⟨Reg,bs,hR,hGrowth,_,hNorm⟩ := uniform_reduction_metered s 0
  have hMap : InNormalRange s {w | w.toList∈Reg.matches'} := by
    intro w
    have hv := (hNorm w).1
    rwa [normalizeMetered_fst] at hv
  obtain ⟨c,D,hP⟩ := targetNames_exists s hf hfh onto (.inl hTwo)
  refine ⟨Reg,bs,c,D,Nat.card (Skeleton A (blockLength A S) (Fintype.card A^blockLength A S)),
    Fintype.card A^blockLength A S,hR,?_⟩
  intro N _ G τ r e cap hAdm hr hCap hSparse
  obtain ⟨P⟩ := hP G τ hAdm
  let P' := P.reduced hAdm.2.1 hfh hAdm.2.2.2.2.2 hTwo
  obtain ⟨hC,hCost⟩ := normalizedEvidence_growth P' Reg hMap _ _ hGrowth hAdm.2.2.2.2.1 hr e
  refine ⟨normalizedEvidence P' e, reduced_characteristic_sparse bs Reg hR hMap hf hfh hTwo e cap
    P hAdm hCap hSparse,?_,le_min (normalizedEvidence_fixed_rank P' hAdm.2.1 hr e) hC,hCost⟩
  intro w hw
  refine ⟨normalizedEvidence_length P' hAdm.2.2.2.2.1 hr e hw,?_⟩
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  exact hMap _


end P13.MCFG.TupleLearning.NativeLearner
