import P13.Arity
import P13.Observation
import P11.LocalPeriodExecutableEvidenceDegree
import P11.CommutativeFibreClassification

/-! The verified Paper 11 results usable on the one-hole diagonal.
These are not certificates of the off-diagonal or MCFG clauses. -/
namespace P13.Diagonal

open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec P11.FixedTyping.NullableBinaryCFG

variable {A S : Type*} [Semigroup S] [Fintype A] [Fintype S] [DecidableEq S]
local instance [DecidableEq A] : DecidableEq (FreeMonoid A) := wordListDecEq
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

/-- Reuse both directions of the Paper 11 qualitative classification
after identifying the all-tests condition used by the two papers.
The CFG statements on the right deliberately keep their precise
Paper 11 grammar interfaces. -/
theorem all_tests_classification [Nonempty S] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) :
    (Observation.RestrictedFibreCondition Set.univ s ↔ PolynomialBinaryRepresentatives s) ∧
    (Observation.RestrictedFibreCondition Set.univ s ↔ PolynomialGeneralEvidence s) := by
  obtain ⟨ha,hb⟩ := commutative_fibre_classification K s onto
  exact ⟨(Observation.all_tests_iff_paper11 K s).trans ha,
    (Observation.all_tests_iff_paper11 K s).trans hb⟩

/-- Reuse the verified executable learner and the length-plus-one
budget. This deliberately certifies degree 30, not the sharper
degree 29 argument in the current Paper 13. -/
theorem executable_degree30 [DecidableEq A] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (h : Observation.RestrictedFibreCondition Set.univ s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (_ : SubOne G.lang s), G.HasShort T →
      ∃ F σ, Characteristic (extendTyping s) G.lang F ∧
        TxtExOn (executableMachine (extendTyping s)).hyp
          (executableMachine (extendTyping s)).lang G.lang ∧
        SemanticLock (executableMachine (extendTyping s)).hyp
          (executableMachine (extendTyping s)).lang G.lang σ ∧
        (∑ w ∈ F, (w.length+1)) ≤ c*(G.normalizationBudget T)^30 ∧
        (σ.map (fun w => w.length+1)).sum ≤ c*(G.normalizationBudget T)^30 :=
  GeneralCFG.executable_word_evidence_degree_30 K s onto
    ((Observation.all_tests_iff_paper11 K s).mp h)

end P13.Diagonal
