import P11.LocalPeriodSignedSums
import P11.LocalPeriodAlignedInterior

open P11.FixedTyping.LocalPeriod

example : (3 : ℤ) ∈ signedSums [2,5] := by decide
example : (4 : ℤ) ∉ signedSums [2,5] := by decide
example : DistinctSums [4,2,5] :=
  distinct_cons (distinct_cons (distinct_cons distinct_empty (by decide)) (by decide)) (by decide)

example : slice (powerWord [1,2] 5) 4 4 = powerWord [1,2] 2 := by decide

example :
    slice (powerWord [1,2] 5) 4 4 = powerWord [1,2] (4/[1,2].length) :=
  aligned_slice _ (by decide) (by decide) (by decide) (by decide)
