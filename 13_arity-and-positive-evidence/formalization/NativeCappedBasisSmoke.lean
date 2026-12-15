import P13.NativeCappedBasis

open P13.NativeCappedBasis

-- Duplicate spellings of the empty word are removed before the cap scan.
example : regularSpellings ([1,1] : List (FreeMonoid Bool)) 1 2 = [[]] := by decide
-- When the data length is zero, no singleton factor is needed.
example : factors ([1] : List (FreeMonoid Bool)) 1 [true,false] 0 = [[]] := by decide

#print axioms P13.NativeCappedBasis.spellings_exact
#print axioms P13.NativeCappedBasis.spellings_length
#print axioms P13.NativeCappedBasis.regularSpellings_length
#print axioms P13.NativeCappedBasis.enumerate_fixed_cap
