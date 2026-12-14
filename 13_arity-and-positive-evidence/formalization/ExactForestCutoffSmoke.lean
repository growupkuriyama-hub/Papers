import P13.ForestWidthExact

open P13.OneHole
open P13.Observation

example : (2*(2-1))^(5*2^2)≤(2*(2:ℕ).factorial)^(3*2^2) :=
  small_non_group_cutoff 2 (by decide) (by decide)
example : (2*(3-1))^(5*3^2)≤(2*(3:ℕ).factorial)^(3*3^2) :=
  small_non_group_cutoff 3 (by decide) (by decide)
example : (2*(4-1))^(5*4^2)≤(2*(4:ℕ).factorial)^(3*4^2) :=
  small_non_group_cutoff 4 (by decide) (by decide)

#check @P13.OneHole.ForestGreen.finite_forest_allowed_five
#check @P13.OneHole.ForestCut.finite_pair_forest_five
#check @cyclic_or_short_corner_power
#check @safe_width_printed_cutoff
