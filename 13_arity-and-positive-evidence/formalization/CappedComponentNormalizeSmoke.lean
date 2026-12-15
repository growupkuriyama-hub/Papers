import P13.CappedComponentNormalize

open P13.CappedComponentNormalize

-- Both buffers can attach to the same unique occurrence.
example : adapted (fun _ : Unit => [4]) [5,6,7] [([1,2,3],())] =
    ([1,2,3,4,5,6,7] : List Nat) := rfl
-- No variable: the suffix is restored by a head adapter instead.
example : adapted (fun _ : Unit => []) [0,1,2] [] = ([0,1,2] : List Nat) := rfl
example : adapted (fun _ : Unit => [0]) [] [] = ([] : List Nat) := rfl

#print axioms P13.CappedComponentNormalize.filled_exact
#print axioms P13.CappedComponentNormalize.heads_slots
#print axioms P13.CappedComponentNormalize.heads_solitary
#print axioms P13.CappedComponentNormalize.adapted_exact
