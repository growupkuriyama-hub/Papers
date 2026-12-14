import P13.MainEvidenceBoundary
import P13.MeteredPrefixOperators
import P13.BooleanEffectiveCover

/-! Proposition 2.8: give the previously verified quantitative
components a common statement on the printed hypotheses, with
one metered representative procedure on the polynomial side. -/
namespace P13.Observation
open P11.FixedTyping P13.Collect

variable {A S T : Type*} [Semigroup S] [Semigroup T]
variable [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

def representativeMetered (s : PosWord A→ₙ* S) (t : PosWord A→ₙ* T)
    (h allowance : ℕ) (w : Word A) : Word A×ℕ :=
  if 2≤h then normalizeMetered (joint s t) allowance w else (w,w.length+1)

private theorem quadratic_debit (n C k : ℕ) :
    n*(n+C)+7*n+12*k+2≤(C+12*k+10)*(n+1)^2 := by
  have hN : n≤n+1 := Nat.le_succ n
  have hSq : n*n≤(n+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul hN hN
  have hSmall : n≤(n+1)^2 := by
    rw [pow_two]
    exact hN.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hOne : 1≤(n+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc
    _ = n*n+C*n+7*n+(12*k+2)*1 := by ring
    _ ≤ (n+1)^2+C*(n+1)^2+7*(n+1)^2+(12*k+2)*(n+1)^2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSq (Nat.mul_le_mul_left _ hSmall))
          (Nat.mul_le_mul_left _ hSmall)) (Nat.mul_le_mul_left _ hOne)
    _ = _ := by ring

theorem quantitative_representatives (s : PosWord A→ₙ* S) (t : PosWord A→ₙ* T)
    (C : Tests T) (onto : Function.Surjective t) {h : ℕ} (hh : 0<h)
    (hPoly : PolynomialClasses h s t C) (allowance : ℕ) :
    ∃ (R : RegularExpression A) (bs : List (Word A)) (B : ℕ),
      (∀ w : Word A,w.toList∈R.matches'→Fits bs w) ∧
      ∀ w∈outsideType t C,
        let out := representativeMetered s t h allowance w
        out.1.toList∈R.matches' ∧ ClassEquiv h s t w out.1 ∧
          out.1.length=w.length ∧ out.2≤B*(w.length+1)^2 := by
  have hCond := (restricted_classes_poly_iff s t C onto hh).mp hPoly
  by_cases h2 : 2≤h
  · let c := blockLength A (S×T)
    let k := Fintype.card A^c
    let Q := stepConstant c k allowance
    obtain ⟨R,bs,hFits,_,hRep⟩ := restricted_joint_representatives s t h2 allowance
    refine ⟨R,bs,Q+12*k+10,hFits,?_⟩
    intro w _
    obtain ⟨hR,hEquiv,hTime⟩ := hRep w
    simp only [representativeMetered,if_pos h2]
    exact ⟨hR,hEquiv,hEquiv.1.symm,hTime.trans (quadratic_debit w.length Q k)⟩
  · have hOne : h=1 := by omega
    have hF := hCond.resolve_left h2
    obtain ⟨c,R,hCover,hId⟩ := restricted_identity_representatives s t C onto hF
    let letters := (Finset.univ : Finset A).toList
    let bs := (P13.BooleanComparison.blocks letters c 3).map Subtype.val
    have hFits (w : Word A) (hw : w.toList∈R.matches') : Fits bs w :=
      P13.BooleanComparison.bounded_fits letters (fun a => Finset.mem_toList.mpr (Finset.mem_univ _)) ((hCover w).mp hw)
    refine ⟨R,bs,1,hFits,?_⟩
    intro w hw
    obtain ⟨hR,hI⟩ := hId w hw
    simp only [representativeMetered,if_neg h2]
    refine ⟨hR,hOne.symm ▸ hI,trivial,?_⟩
    rw [Nat.one_mul,pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

end P13.Observation

namespace P13.MainEvidence
open P11 P11.FixedTyping P11.WordWork
open P13.MCFG P13.MCFG.TupleLearning P13.MCFG.TupleLearning.NativeLearner
open P13.MCFG.TupleLearning.NativeLearner.Metered
open P13.Completion P13.Observation
open P13.Lower P13.MCFG.TupleLearning.Candidates

variable {A : Type} {S : Type*} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]
local instance quantitativeWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

/-- The ordinary fixed-rank branch of Proposition 2.8(a), with the
same code and actual membership program used by the update. The
debit is the checked fixed-cap list-operation budget. -/
theorem quantitative_fixed_rank (s : PosWord A→ₙ* S) {f h : ℕ} (hf : 0<f)
    (hfh : f≤h) (onto : Function.Surjective s)
    (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) (R : ℕ) :
    (∃ c D : ℕ,∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ) (e : Bool),
      Admitted s G τ f h → G.RuleRankLE R →
      ∃ F : Finset (Word A),
        OperatorTexts.Characteristic (ordinaryCode hf s R) codeLanguage (withEmpty G.lang e) F ∧
        F.card≤ordinaryCountConstant S f R*G.g+1 ∧
        (∑ w∈F,(w.length+1))≤ordinaryCountConstant S f R*G.g*
          (2*τ+max 1 R*(c*(G.g+τ+1)^D)+1)+1) ∧
    (∀ K w, (ordinaryRun s K hf R w).value=ordinaryAccepts hf s K.toFinset R w ∧
      (ordinaryRun s K hf R w).steps≤ordinaryRuntime f R (mass K) w.length) ∧
    ∀ ds x, let q := fun K w => ordinaryRun s K hf R w
      (OperatorTexts.Metered.update q (OperatorTexts.Metered.run q ds) x).steps≤
        ordinaryRuntime f R (mass ds) x.length+6+mass ds*(x.length+2) :=
  ⟨ordinary_linear_samples s hf hfh onto hOK R,
    fun K w => ⟨ordinaryRun_correct s K hf R w,ordinaryRun_steps s K hf R w⟩,
    OperatorTexts.Metered.ordinary_prefix_bound s hf R⟩

end P13.MainEvidence
