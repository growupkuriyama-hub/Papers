import P11.LocalPeriodUniformEvidenceDegree
import P11.ExecutableWordObserver

/-! Instantiate degree 30 with the checked membership chart and
with the finite table of letter types. -/

namespace P11.FixedTyping.GeneralCFG

open FreeMonoid
open DirectWordRec NullableBinaryCFG

variable {A S : Type*} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]

local instance localExecutableDegreeWordEq : DecidableEq (FreeMonoid A) := wordListDecEq
local instance localExecutableDegreeWithOne : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
local instance localExecutableDegreeWithOneEq : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

theorem executable_word_evidence_degree_30 (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s), G.HasShort T →
      ∃ F σ, Characteristic (extendTyping s) G.lang F ∧
        TxtExOn (executableMachine (extendTyping s)).hyp
          (executableMachine (extendTyping s)).lang G.lang ∧
        SemanticLock (executableMachine (extendTyping s)).hyp
          (executableMachine (extendTyping s)).lang G.lang σ ∧
        (∑ w ∈ F, (w.length+1)) ≤
          c*(G.normalizationBudget T)^30 ∧
        (σ.map (fun w => w.length+1)).sum ≤
          c*(G.normalizationBudget T)^30 := by
  obtain ⟨c,bound⟩ := uniform_word_evidence_degree_30 K s onto hF
  refine ⟨c,?_⟩
  intro N _ _ G T hL hS hT
  obtain ⟨F,σ,hF,hσ,hc,hs⟩ := bound G T hL hS hT
    (accepts (extendTyping s)) (accepts_spec (extendTyping s))
  exact ⟨F,σ,hF,executableMachine_txtEx (wordSubst_extendTyping hS) hF,hσ,hc,hs⟩


/-- Instantiate the theorem for the learner computed just from the
letter-type table and semigroup multiplication. -/
theorem evidence_degree_30_for_letter_types (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) :
    let M := machineFromLetterTypes (fun a => s (letter a))
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s), G.HasShort T →
      ∃ F σ, Characteristic (extendTyping s) G.lang F ∧
        TxtExOn M.hyp M.lang G.lang ∧ SemanticLock M.hyp M.lang G.lang σ ∧
        (∑ w ∈ F, (w.length+1)) ≤
          c*(G.normalizationBudget T)^30 ∧
        (σ.map (fun w => w.length+1)).sum ≤
          c*(G.normalizationBudget T)^30 := by
  simp only [machineFromLetterTypes_eq]
  exact executable_word_evidence_degree_30 K s onto hF

end P11.FixedTyping.GeneralCFG
