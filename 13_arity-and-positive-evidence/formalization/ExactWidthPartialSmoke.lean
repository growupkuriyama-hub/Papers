import P13.ForestSmallWidth

open P13.OneHole
open P13.OneHole.ForestGreen
open P13.OneHole.ForestCut
open P13.Observation

example : (2*5)^7≤(2*(5:ℕ).factorial)^3 := seventh_le_factorial_cube 5 (by decide)
example : (2*6)^(7*6^2)≤(2*(6:ℕ).factorial)^(3*6^2) := forest_cutoff_comparison 6 (by decide)

#check @finite_forest_allowed
#check @finite_pair_forest_compact
#check @small_idempotent_exponent
#check @safe_width_for_large_types
#check @no_designated_change_single_type
