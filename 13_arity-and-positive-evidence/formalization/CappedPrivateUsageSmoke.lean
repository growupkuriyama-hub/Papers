import P13.CappedPrivateUsage

open P13.CappedPrivateUsage

private def added (r : Bool) : Nat := if r then 4 else 2
private def trace := [true, false, true]

-- Four private additions do not multiply the use count of any one rule.
example : (expanded added trace).count (true,4) = 2 := by decide
example : (expanded added trace).count (false,2) = 1 := by decide
example : (expanded added trace).count (false,3) = 0 := by decide

#print axioms P13.CappedPrivateUsage.expanded_count
#print axioms P13.CappedPrivateUsage.private_thickness
#print axioms P13.CappedPrivateUsage.transformed_rank
