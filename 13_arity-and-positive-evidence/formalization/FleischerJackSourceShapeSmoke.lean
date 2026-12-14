import P13.PhysicalCounting.FleischerJackSourceShapeValues

open P13.Diagnostics.Indexed.PhysicalAdapter DiagnosticColumns

private def sourceNums : BankNumbers := fun c =>
  if c=initN then 3 else if c=initM then 2 else if c=initW then 2 else
  if c=initStartState then 1 else 0

#guard bankPlanEffect sourceShapePlan sourceNums strideCol == 4
#guard bankPlanEffect sourceShapePlan sourceNums payloadLenCol == 12
#guard bankPlanEffect sourceShapePlan sourceNums sourceFullPayload == 15
#guard bankPlanEffect sourceShapePlan sourceNums initStartState == 1
