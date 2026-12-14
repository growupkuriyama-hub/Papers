import P13.PhysicalCounting.FleischerJackPackCell

open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def values : BankNumbers :=
  fun k => if k=initN then 4 else if k=initStartState then 3
    else if k=fjNextStateColumn then 2 else if k=fjNextLayerColumn then 3
    else if k=fjCellColumn then 10 else 0

#guard bankPlanEffect (fjCellPlan .dead) values fjCellColumn == 0
#guard bankPlanEffect (fjCellPlan .reset) values fjCellColumn == 13
#guard bankPlanEffect (fjCellPlan .advance) values fjCellColumn == 12
example : bankPlanSafe 4 (fjCellPlan .reset) values := fj_cell_plan_safe .reset _ _ (by decide) (by decide)
example : bankPlanSafe 4 (fjCellPlan .advance) values := fj_cell_plan_safe .advance _ _ (by decide) (by decide)
