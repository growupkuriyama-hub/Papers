import P13.DiagonalPowerBound

open P13.OneHole

-- A small fully divisible example: a lot of U=100 has five whole
-- batches of m+2=4 out of twenty sites; the retained-width cap is 42.
example : 2*(100 / ((20 : ℕ)/(2+2))+1)=42 := by decide
example : diagonalWidthConstant 1 2=146 := by decide

#check @DiagonalSites.actual_batch_rank
#check @DiagonalSites.retained_family
#check @RetainedFamily.count
#check @diagonal_power_bound
