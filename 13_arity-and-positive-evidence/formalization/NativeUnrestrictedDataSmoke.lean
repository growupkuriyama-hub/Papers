import P13.NativeUnrestrictedData

local instance : DecidableEq (FreeMonoid Bool) :=
  fun u v => decidable_of_iff (u.toList = v.toList) FreeMonoid.toList.injective.eq_iff
open P13.NativeUnrestrictedData

example : FreeMonoid.ofList [true,false] ∈ boundedWords [false,true] 2 := by decide
example : FreeMonoid.ofList [true,false] ∉ boundedWords [false,true] 1 := by decide

#print axioms P13.NativeUnrestrictedData.boundedWords_exact
#print axioms P13.NativeUnrestrictedData.data_exact
#print axioms P13.NativeUnrestrictedData.domain_contains_witnesses
