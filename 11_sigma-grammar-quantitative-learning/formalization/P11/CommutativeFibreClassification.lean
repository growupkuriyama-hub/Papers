import P11.BinaryRepClassification
import P11.SemigroupLevelBoundary
import Mathlib.Tactic.Ring

/-! Assemble the qualitative equivalence in Theorem B. The hypotheses
of the learner are codes for CFGs. We distinguish existence and
convergence from effective implementation and the sharper degree. -/

namespace P11.FixedTyping

open FreeMonoid DirectWordRec NullableBinaryCFG

variable {A S : Type*} [Fintype A] [Semigroup S] [Fintype S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

/-- A fixed evidence budget for all nonempty targets. The operator
is represented by its language semantics. The text learner emits
codes, so the convergence assertion is syntactic, not just semantic. -/
def PolynomialGeneralEvidence (s : PosWord A →ₙ* S) : Prop :=
  ∃ (op : Set (FreeMonoid A) → Set (FreeMonoid A))
    (learner : List (FreeMonoid A) → Finset (FreeMonoid A))
    (interpret : Finset (FreeMonoid A) → Set (FreeMonoid A)) (c d : ℕ),
    ∀ {N : Type} [Fintype N] (G : GeneralCFG N A) (T : ℕ),
      G.lang.Nonempty → PositiveWordSubst G.lang s → G.HasShort T →
      ∃ (F : Finset (FreeMonoid A)) (σ : List (FreeMonoid A)), CharSample op id G.lang (F : Set (FreeMonoid A)) ∧
        TxtExOn learner interpret G.lang ∧ SemanticLock learner interpret G.lang σ ∧
        (∑ w ∈ F, datumCost w) ≤ c*(G.presentationSize+T+2)^d ∧
        (σ.map datumCost).sum ≤ c*(G.presentationSize+T+2)^d

omit [Fintype A] [Fintype S] in
private theorem charSample_of_characteristic {s : FreeMonoid A →* WithOne S}
    {L : Set (FreeMonoid A)} {F : Finset (FreeMonoid A)} (h : Characteristic s L F) :
    CharSample (fun D => (grammar s D).lang) id L (F : Set (FreeMonoid A)) := by
  classical
  refine ⟨F.finite_toSet, h.1, ?_⟩
  intro D hD hFD hDL
  have hp : F ⊆ hD.toFinset := by
    intro w hw
    exact hD.mem_toFinset.mpr (hFD hw)
  change (grammar s D).lang = L
  rw [← hD.coe_toFinset]
  exact h.2 hD.toFinset hp (by simpa only [Set.Finite.coe_toFinset])

private theorem monomial_majorant (m c d n : ℕ) (hn : 1 ≤ n) :
    evidencePolynomial m c d n ≤ ((m+m^2+1)*(m+1)*(c+1))*n^(d+2) := by
  have ha : n*m+n*m^2+1 ≤ (m+m^2+1)*n := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm n m, Nat.mul_comm n (m^2)]
    omega
  have hb : n*m+1 ≤ (m+1)*n := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm n m]
    omega
  have hc : 1+c*n^d ≤ (c+1)*n^d := by
    rw [Nat.add_mul,Nat.one_mul]
    have hp := Nat.pow_le_pow_left hn d
    simp only [one_pow] at hp
    omega
  unfold evidencePolynomial
  calc
    _ ≤ ((m+m^2+1)*n) * (((m+1)*n) * ((c+1)*n^d)) :=
      Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
    _ = _ := by rw [pow_add,pow_two]; ring

/-- Under (F), the direct word operator and first-repeat learner
witness the evidence side. Classical membership is used only to
instantiate the learner interface; the theorem asserts no runtime. -/
theorem fibreCondition_polynomial_general_evidence [DecidableEq S] [Nonempty S]
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hF : FibreCondition K s) : PolynomialGeneralEvidence s := by
  classical
  let accept (D : Finset (FreeMonoid A)) (w : FreeMonoid A) : Bool :=
    decide (w ∈ (grammar (extendTyping s) (D : Set (FreeMonoid A))).lang)
  have haccept : ∀ D w, accept D w = true ↔
      w ∈ (grammar (extendTyping s) (D : Set (FreeMonoid A))).lang := by
    intro D w
    simp [accept]
  obtain ⟨c, d, bound⟩ := GeneralCFG.polynomial_general_word_evidence K s onto hF
  let M := wordMachine (extendTyping s) accept haccept
  let m := Fintype.card (WithOne S)
  let coeff := ((m+m^2+1)*(m+1)*(c+1))*10^(d+2)
  refine ⟨fun D => (grammar (extendTyping s) D).lang, M.hyp, M.lang, coeff, 2*(d+2), ?_⟩
  intro N _ G T hn hs ht
  obtain ⟨F,σ,hF,hlock,hcost,hsc⟩ := bound G hn hs T ht accept haccept
  let n := G.presentationSize+T+2
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn2 : 1 ≤ n^2 := by
    simpa [pow_two] using Nat.mul_le_mul hn1 hn1
  have hn10 : 1 ≤ 10*n^2 := by
    simpa using Nat.mul_le_mul (show 1 ≤ 10 by decide) hn2
  have hm : evidencePolynomial m c d (10*n^2) ≤ coeff*n^(2*(d+2)) := by
    calc
      _ ≤ ((m+m^2+1)*(m+1)*(c+1))*(10*n^2)^(d+2) :=
        monomial_majorant _ _ _ _ hn10
      _ = _ := by simp only [coeff,mul_pow,pow_mul,mul_assoc]
  exact ⟨F,σ,charSample_of_characteristic hF,
    wordMachine_txtEx (wordSubst_extendTyping hs) hF haccept,hlock,hcost.trans hm,hsc.trans hm⟩

/-- The three qualitative clauses of Theorem B. An executable learner
and its time bound are not asserted here. -/
theorem commutative_fibre_classification [DecidableEq S] [Nonempty S]
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s) :
    (FibreCondition K s ↔ PolynomialBinaryRepresentatives s) ∧
      (FibreCondition K s ↔ PolynomialGeneralEvidence s) := by
  refine ⟨fibreCondition_iff_polynomial_binary_representatives K s onto,
    ⟨fibreCondition_polynomial_general_evidence K s onto, ?_⟩⟩
  intro ⟨op, learner, interpret, c, d, h⟩
  by_contra hf
  apply LowerEvidenceWitness.not_F_no_uniform_characteristic K s onto hf c d op id
  intro N _ G hn hs T ht
  obtain ⟨F,σ,hSample,_,_,hcost,_⟩ := h G T hn hs ht
  exact ⟨F,hSample,hcost⟩


universe u

/-- The evidence version of the semigroup-level boundary, with the
same universe for alphabet and semigroup as the algebraic theorem. -/
theorem localGroup_iff_every_finite_typing_polynomial
    {S : Type u} [Semigroup S] [Fintype S] [DecidableEq S] [Nonempty S]
    (K : MinimalIdeal S) :
    LocalGroup S ↔ ∀ (A : Type u) [Fintype A] (s : PosWord A →ₙ* S),
      Function.Surjective s → PolynomialGeneralEvidence s := by
  rw [localGroup_iff_every_finite_typing K]
  constructor
  · intro h A _ s hs
    exact (commutative_fibre_classification K s hs).2.mp (h A s hs)
  · intro h A _ s hs
    exact (commutative_fibre_classification K s hs).2.mpr (h A s hs)

theorem exists_onto_typing_without_polynomial_evidence
    [DecidableEq S] [Nonempty S] (K : MinimalIdeal S)
    (hLG : ¬ LocalGroup S) (hsize : Fintype.card S + 1 ≤ Fintype.card A) :
    ∃ s : PosWord A →ₙ* S, Function.Surjective s ∧
      ¬ FibreCondition K s ∧ ¬ PolynomialGeneralEvidence s := by
  classical
  have he₀ : ∃ e : S, ∃ he : e*e=e, e ∉ K.carrier := by
    by_contra h
    apply hLG
    intro e he
    apply (K.allUnits_corner_iff he).mpr
    by_contra ht
    exact h ⟨e,he,ht⟩
  obtain ⟨e,he,ht⟩ := he₀
  obtain ⟨s,hs,hf⟩ := exists_onto_typing_not_fibreCondition K he ht hsize
  exact ⟨s,hs,hf, fun hp => hf ((commutative_fibre_classification K s hs).2.mpr hp)⟩

end P11.FixedTyping
