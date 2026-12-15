import P13.CappedProductDomain

open P13.CappedProductDomain

-- A single factor is available even when the tuple budget is larger.
example : [1] ∈ listAt ([[1], [2]] : List (List Nat)) 3 1 := by decide
-- Selecting two positive factors can exceed the supplied length cutoff.
example : [1, 2] ∉ listAt ([[1], [2]] : List (List Nat)) 2 1 := by decide
-- With an on-domain preimage, the output keeps both the input and its preimage.
example : [[1], [0]] = enlarge ([[0]] : List (List Nat)) 1 1
    (fun w => w.map fun x => (x+1)%2) [[1]] := by decide
-- A word outside the data domain is not added simply because of an equal type.
example : [0] ∉ enlarge ([[1]] : List (List Nat)) 1 1
    (fun w => w.map fun x => (x+1)%2) [[1]] := by decide

#print axioms P13.CappedProductDomain.listAt_complete
#print axioms P13.CappedProductDomain.listAt_bound
#print axioms P13.CappedProductDomain.tuple_width
#print axioms P13.CappedProductDomain.mem_enlarge
