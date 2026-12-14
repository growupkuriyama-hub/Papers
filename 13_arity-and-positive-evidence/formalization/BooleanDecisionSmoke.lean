import P13.BooleanDecisionCorollaries

open P13.Parikh P13.BooleanAutomata

-- Code 0 accepts exactly 0; code 1 accepts exactly 1. Test actual
-- reachability of Boolean combinations rather than sampling vectors.
private def singletonCodes (i : Bool) : List (LinearCode (Fin 1→ℕ)) :=
  [⟨(fun _ => if i then 1 else 0),[]⟩]

example : existsAccepted singletonCodes (fun b => b false && !b true)=true := by native_decide
example : existsAccepted singletonCodes (fun b => b false && b true)=false := by native_decide
example : existsAccepted singletonCodes (fun b => !b false && !b true)=true := by native_decide

-- Appending a zero high-order digit must not change the membership bit.
example : accepts singletonCodes
    ([fun _ : Fin 1 => true].foldl (step singletonCodes) (start singletonCodes)) true = true := by native_decide
example : accepts singletonCodes
    ([fun _ : Fin 1 => true,fun _ => false].foldl (step singletonCodes) (start singletonCodes)) true = true := by native_decide

#check P13.BooleanComparison.boolean_decision_exact
#check P13.BooleanComparison.boolean_empty_exact
#check P13.BooleanComparison.inclusion_decision
#check P13.BooleanComparison.equivalence_decision
