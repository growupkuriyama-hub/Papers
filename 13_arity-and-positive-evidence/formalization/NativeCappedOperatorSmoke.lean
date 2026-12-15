import P13.NativeCappedOperator

local instance : DecidableEq (FreeMonoid Bool) :=
  fun u v => decidable_of_iff (u.toList = v.toList) FreeMonoid.toList.injective.eq_iff
open P13.NativeCappedOperator
private def l (xs : List Bool) : FreeMonoid Bool := FreeMonoid.ofList xs
set_option maxRecDepth 2048

-- The candidate pool is determined by the extremal input length,
-- whereas the later preimage filter checks the exact normalized word.
example : l [true] ∈ pool [1] 1 [true] 0 0 {l [true]} := by decide
example : l [true,false] ∉ pool [1] 1 [true] 0 0 {l [true]} := by decide

#print axioms P13.NativeCappedOperator.pool_exact
#print axioms P13.NativeCappedOperator.enlargedData_exact
#print axioms P13.NativeCappedOperator.cappedAccepts_exact
#print axioms P13.NativeCappedOperator.cappedCode_valid
#print axioms P13.NativeCappedOperator.cappedCode_characteristic
