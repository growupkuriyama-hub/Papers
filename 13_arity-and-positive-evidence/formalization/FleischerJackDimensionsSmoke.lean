import P13.PhysicalCounting.FleischerJackDimensions

open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def base (n m : ℕ) : BankNumbers :=
  fun k => if k=initN then n else if k=initM then m else 0
private def count (n m : ℕ) : BankNumbers := bankPlanEffect fjDimensionPlan (base n m)
private def complete (n m : ℕ) : BankNumbers :=
  bankPlanEffect fjPayloadSizePlan (Function.update (count n m) fjOutWidthCol (fjWidth n))

#guard count 3 2 fjFooterStates == 10
#guard count 3 2 fjFooterLabels == 8
#guard count 3 2 fjLastLayerCol == 2
#guard count 3 2 fjResetLabel1 == 7
#guard complete 3 2 fjRowSpanCol == 32
#guard complete 3 2 fjPayloadCount == 320
#guard complete 1 0 fjPayloadCount == 4
