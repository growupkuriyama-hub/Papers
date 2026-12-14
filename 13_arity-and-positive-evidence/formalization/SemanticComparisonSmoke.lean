import P13.MCFGParikhShadow
import P13.RegularTupleDFAs
import P13.MeteredNativeQuery
import P13.BooleanDecoratedRuns

open P13.FiniteRuleChart P13.FiniteRuleChart.Metered

private def rs : List (Rule Nat) := [⟨0,[]⟩,⟨1,[0]⟩,⟨2,[2]⟩,⟨3,[1,0]⟩]

-- The last rule requires two distinct marked inputs, and a self-loop
-- without a base proof must never add a mark.
example : (runList rs 4).value = [3,1,0] := by decide
example : (scan (runList rs 4).value 2).value = false := by decide
example : (runList rs 4).steps ≤ P13.MCFG.QueryChart.fillBudget 4 4 2 := by decide

#check P13.MCFG.ParikhShadow.shadow_joint_parikh
#check P13.RegularTupleLabels.regular_cell_operator
#check P13.MCFG.QueryChart.meterFill_polynomial
#check P13.BooleanComparison.decorated_paths_exact
