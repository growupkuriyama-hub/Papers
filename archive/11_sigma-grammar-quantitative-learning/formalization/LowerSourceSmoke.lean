import P11.LowerSourceParser

open P11.FixedTyping.LowerSourceParser

example : run [.full, .leaf, .leaf, .full] [.task 1] = some [] := by decide
example : run [.reduced, .leaf, .reduced] [.task 1] = some [] := by decide
example : run [.full, .leaf, .reduced] [.task 1] = none := by decide

/-- A false opening can consume its child, but it cannot close at
the exposed full marker. The starting stack is genuinely reachable. -/
example : run [.full, .reduced, .leaf] [.task 2] =
    some [.closeReduced 1, .task 1, .closeFull 2] := by decide
example : run [.reduced, .reduced, .leaf, .reduced, .reduced]
    [.closeReduced 1, .task 1, .closeFull 2] = none := by decide

example : SameAction 1 [.full, .leaf, .leaf, .full] [.reduced, .leaf, .reduced] :=
  (common_endpoints _ _ (q := []) (.task .nil) (by decide) (by decide)).1

example : (fullWord 5).length = 94 := by decide
example : Letter.reduced ∉ fullWord 5 := by decide
