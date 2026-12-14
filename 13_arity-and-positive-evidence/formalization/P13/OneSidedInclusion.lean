import P13.ReducedGeneralEvidence

/-! Corollary 8.1, finite left-side bound, with an executable check
when the left thickness is supplied. The right promise is semantic;
the equivalence needs no right presentation. -/
namespace P13.Comparison
open P11.FixedTyping P13.Lower P13.TupleContext P13.Completion P13.Collect
open P13.MCFG P13.MCFG.TupleLearning.NativeLearner P13.MCFG.TupleLearning.Candidates
open P13.MCFG.SparseConversion

variable {A : Type} {S : Type*} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S] {f h : ℕ}

def comparisonBound (c D g T : ℕ) : ℕ :=
  2*T+(14*g)*(c*(14*g+T+1)^D)

theorem one_sided_semantic (s : PosWord A →ₙ* S) (hf : 0<f) (hfh : f≤h) (hTwo : 2≤h)
    (onto : Function.Surjective s) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)) (c D : ℕ),
      (∀ w : Word A, w.toList∈Reg.matches' → Fits bs w) ∧
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool) (Q : Set (Word A)),
        Admitted s G T f h → SubUpTo s Q h →
        (withEmpty G.lang e ⊆ Q ↔
          {w | w∈withEmpty G.lang e ∧ w.toList∈Reg.matches' ∧ w.length≤comparisonBound c D G.g T}⊆Q) := by
  obtain ⟨Reg,bs,c,D,_,_,hCover,hComp⟩ := reduced_general_samples s hf hfh hTwo onto
  refine ⟨Reg,bs,c,D,hCover,?_⟩
  intro N _ G T e Q hAdm hQ
  constructor
  · exact fun h _ hw => h hw.1
  · intro hFinite
    obtain ⟨F,hChar,hSmall,_,_⟩ := hComp G T G.g e none hAdm (target_rank_le_size G)
      (fun _ h => Option.noConfusion h)
    have hF : (F : Set (Word A))⊆Q := by
      intro w hw
      exact hFinite ⟨hChar.1 hw,(hSmall w hw).2,(hSmall w hw).1⟩
    exact OperatorTexts.forces_inclusion _ _ (reducedCode_valid bs Reg hf s hfh hTwo none) hChar hQ hF

def inclusionCheck {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (G : CountedMCFG A N) (H : CountedMCFG A M) (e e' : Bool)
    (bs : List (Word A)) (Reg : RegularExpression A) (n : ℕ) : Bool :=
  decide (∀ w∈inventory bs Reg n,
    (!QueryChart.acceptsWithEmpty G w e || QueryChart.acceptsWithEmpty H w e')=true)

omit [Fintype A] in
theorem inclusionCheck_correct {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (G : CountedMCFG A N) (H : CountedMCFG A M) (e e' : Bool)
    (bs : List (Word A)) (Reg : RegularExpression A) (n : ℕ)
    (hCover : ∀ w : Word A, w.toList∈Reg.matches' → Fits bs w) :
    inclusionCheck G H e e' bs Reg n=true ↔
      {w | w∈withEmpty G.lang e ∧ w.toList∈Reg.matches' ∧ w.length≤n}⊆withEmpty H.lang e' := by
  rw [inclusionCheck,decide_eq_true_eq]
  constructor
  · intro h w hw
    have hI := (inventory_exact bs Reg n hCover w).mpr ⟨hw.2.2,hw.2.1⟩
    have hA := (QueryChart.correctWithEmpty G w e).mpr hw.1
    have hB := h _ hI
    simp only [hA,Bool.not_true,Bool.false_or] at hB
    exact (QueryChart.correctWithEmpty H w e').mp hB
  · intro h w hw
    obtain ⟨hLen,hReg⟩ := (inventory_exact bs Reg n hCover w).mp hw
    by_cases hw' : QueryChart.acceptsWithEmpty G w e=true
    · have hW := (QueryChart.correctWithEmpty G w e).mp hw'
      have hH := (QueryChart.correctWithEmpty H w e').mpr (h ⟨hW,hReg,hLen⟩)
      simp only [hH,Bool.or_true]
    · have he : QueryChart.acceptsWithEmpty G w e=false := Bool.eq_false_iff.mpr hw'
      simp only [he,Bool.not_false,Bool.true_or]

end P13.Comparison
