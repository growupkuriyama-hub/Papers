import P11.ExecutableWordLearner
import P11.GeneralExplicitEvidenceDegree

/-! Discharge the abstract Boolean membership premise in the upper
bound of Theorem B. No runtime assumption is imported. -/

namespace P11.FixedTyping.GeneralCFG

open FreeMonoid
open BinaryCFG (manuscriptSentinelDegree)
open DirectWordRec NullableBinaryCFG

variable {A S : Type*} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]

local instance : DecidableEq (FreeMonoid A) := wordListDecEq
local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

theorem executable_word_evidence_degree (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (hF : FibreCondition K s) :
    ∃ c : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (T : ℕ) (_ : G.lang.Nonempty) (_ : PositiveWordSubst G.lang s), G.HasShort T →
      ∃ F σ, Characteristic (extendTyping s) G.lang F ∧
        TxtExOn (executableMachine (extendTyping s)).hyp
          (executableMachine (extendTyping s)).lang G.lang ∧
        SemanticLock (executableMachine (extendTyping s)).hyp
          (executableMachine (extendTyping s)).lang G.lang σ ∧
        (∑ w ∈ F, (w.length+1)) ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) ∧
        (σ.map (fun w => w.length+1)).sum ≤
          c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+4) := by
  obtain ⟨c,bound⟩ := explicit_word_evidence_degree K s onto hF
  refine ⟨c,?_⟩
  intro N _ _ G T hL hS hT
  obtain ⟨F,σ,hF,hσ,hc,hs⟩ := bound G T hL hS hT
    (accepts (extendTyping s)) (accepts_spec (extendTyping s))
  exact ⟨F,σ,hF,executableMachine_txtEx (wordSubst_extendTyping hS) hF,hσ,hc,hs⟩

end P11.FixedTyping.GeneralCFG
