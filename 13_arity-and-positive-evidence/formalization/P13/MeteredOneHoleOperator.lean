import P13.WordRuntime.MeteredWordUpdate
import P13.OneHoleGeneralEvidence

/-! Link the reused measured one-hole learner to the exact executable
learner on which Paper 13's one-hole evidence and locking results
are stated. Only letter observations are needed at run time. -/
namespace P13.OneHole.Metered

open P11.FixedTyping P11.WordWork P11.WordWork.Update
open P11.FixedTyping.DirectWordRec

variable {A S : Type*} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S]
local instance meteredOneHoleWordEq : DecidableEq (FreeMonoid A) := wordListDecEq
local instance meteredOneHoleTypeEq : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))


theorem verified_oneHole_update (s : PosWord A→ₙ* S) (σ : List (List A)) (x : List A) :
    let f := fun a => s (letter a)
    let machine := executableMachine (extendTyping s)
    let next := machine.step (machine.run (σ.map FreeMonoid.ofList)) (FreeMonoid.ofList x)
    let act := tickWithGrammar f (run f σ) x
    act.value.2.raw.lang=machine.lang next.code ∧
      act.steps≤1800*(2+(σ.map (fun w => w.length+1)).sum+(x.length+1))^30 := by
  let f := fun a => s (letter a)
  refine ⟨?_,prefix_steps_with_grammar f σ x⟩
  have h := tickWithGrammar_lang f (run f σ) x
  rw [run_correct,machineFromLetterTypes_eq s] at h
  exact h

end P13.OneHole.Metered
