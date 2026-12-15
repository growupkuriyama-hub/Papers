import P13.NativeEnlargedOperator

open P13.NativeEnlargedOperator

private def cycle (n : Nat) := (n+1)%3
example : extra cycle ({0,1,2} : Finset Nat) {0} = {0,2} := by decide
example : extra cycle ({0,1} : Finset Nat) {0} = {0} := by decide
example : (({2,3} : Finset Nat).image (fun _ => 1)).card = 1 := by decide

#print axioms P13.NativeEnlargedOperator.valid
#print axioms P13.NativeEnlargedOperator.characteristic
#print axioms P13.NativeEnlargedOperator.image_bounds
#print axioms P13.NativeEnlargedOperator.image_basis_bounds
