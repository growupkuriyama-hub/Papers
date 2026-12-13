import P13.TupleLearningReduction
import P13.FiniteRuleChart
import P13.BoundedWordEnumeration

open P13.FiniteRuleChart
open P13 P11.FixedTyping P13.Collect.BoundedWordEnumeration

def unaryCycle : Finset (Rule ℕ) := {⟨0,[1]⟩,⟨1,[0]⟩}
def seededCycle : Finset (Rule ℕ) := insert ⟨0,[]⟩ unaryCycle

-- Neither label in an unseeded cycle is recognized. One constant
-- makes both labels derivable, independently of rule-list ordering.
example : decideDerivable ({0,1} : Finset ℕ) unaryCycle 1=false := by decide
example : decideDerivable ({0,1} : Finset ℕ) seededCycle 1=true := by decide

def a : Word Bool := FreeMonoid.of false
def b : Word Bool := FreeMonoid.of true
local instance : DecidableEq (Word Bool) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

-- Fixed concatenation order is checked by enumeration, not by
-- enumerating all strings of the bounded length.
example : a*b ∈ words [a,b] 2 (fun _ => true) := by decide
example : b*a ∉ words [a,b] 2 (fun _ => true) := by decide

#check @P13.MCFG.TupleLearning.signature
#check @P13.MCFG.TupleInduced.induced
#check @P13.MCFG.ReducedNames.display_iff
#check @P13.MCFG.TupleLearning.reduction_dataOK
#check @P13.MCFG.TupleLearning.witness_image_bound
#check @P13.FiniteRuleChart.decide_correct
#check @words_exact
