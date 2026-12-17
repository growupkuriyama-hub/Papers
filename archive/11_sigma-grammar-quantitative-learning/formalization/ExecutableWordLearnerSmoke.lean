import P11.ExecutableWordLearner

namespace P11.FixedTyping.ExecutableWordLearnerSmoke

open FreeMonoid DirectWordRec

local instance : DecidableEq (FreeMonoid Bool) := wordListDecEq

private def flat : FreeMonoid Bool →* ℕ := FreeMonoid.lift (fun _ => 1)
private def distinguish : FreeMonoid Bool →* ℕ :=
  FreeMonoid.lift (fun a => if a then 0 else 1)

private def aa : FreeMonoid Bool := ofList [false,false]
private def ab : FreeMonoid Bool := ofList [false,true]
private def bb : FreeMonoid Bool := ofList [true,true]

-- True and false share the context (false, epsilon) in these
-- observations, so the executable table admits an unseen sentence.
example : accepts flat {aa,ab} bb = true := by native_decide

-- Same contexts are not enough when the types differ.
example : accepts distinguish {aa,ab} bb = false := by native_decide

-- Same types are not enough without a shared two-sided context.
example : accepts flat {aa,bb} ab = false := by native_decide

example : accepts flat ∅ 1 = false := by native_decide
example : accepts flat {1} 1 = true := by native_decide

-- Acceptance of a fresh datum leaves the code alone; the one-time
-- repeat rebuild then installs it, and a subsequent repeat is inert.
example : ((executableMachine flat).run [aa,ab,bb]).code.card = 2 := by native_decide
example : ((executableMachine flat).run [aa,ab,bb,aa]).code.card = 3 := by native_decide
example : ((executableMachine flat).run [aa,ab,bb,aa,bb]).repeated = true := by native_decide

end P11.FixedTyping.ExecutableWordLearnerSmoke
