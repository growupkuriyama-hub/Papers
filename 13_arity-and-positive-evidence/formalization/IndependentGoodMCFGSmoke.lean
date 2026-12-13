import P13.IndependentGoodMCFGLowerBound

open P13.MCFG P13.MCFG.FanOne P13.Lower

-- Repeated occurrences of the same nonterminal form two distinct
-- children, not two adjacent components of a single child.
def rhs : List (Unit ⊕ Bool) := [.inr true, .inr true]

def exRule : Shape Unit Bool (fun _ => 1) false := shape false rhs (by decide)

example : exRule.rank = 2 := rfl
example : exRule.child (show Fin exRule.rank from (0 : Fin 2)) = exRule.child (show Fin exRule.rank from (1 : Fin 2)) := rfl
example : ((readVars (exRule.template.body 0)).map fun v => v.1.val) = [0,1] := rfl

#check @FanOne.ruleTable_exact
#check @FanOne.uses_tree
#check @independent_test_good_mcfg_family
#check @good_mcfg_rankTwo_oneSlot_implies_fibreCondition
