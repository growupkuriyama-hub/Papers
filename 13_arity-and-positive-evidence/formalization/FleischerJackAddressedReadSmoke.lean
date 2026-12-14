import P13.PhysicalCounting.FleischerJackAddressedFinal
import P13.PhysicalCounting.FleischerJackAddressedTransition

open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def fields : BankNumbers :=
  fun k => if k=initN then 3 else if k=initM then 2 else if k=initW then 2
    else if k=fjReadState then 2 else if k=fjReadLetter then 1 else 0

-- Two address kinds on the same prepared bank; check the rightmost state.
#guard bankPlanEffect (dfaReadPlan .transition) fields fjReadPosition == 11
#guard bankPlanEffect (dfaReadPlan .finalFlag) fields fjReadPosition == 15

-- A four-bit bank fits both addresses; three bits does not fit the latter.
example : bankPlanSafe 4 (dfaReadPlan .transition) fields :=
  dfa_read_plan_safe .transition _ _ (by decide) (by decide) (by decide) (by decide)
example : bankPlanSafe 4 (dfaReadPlan .finalFlag) fields :=
  dfa_read_plan_safe .finalFlag _ _ (by decide) (by decide) (by decide) (by decide)
