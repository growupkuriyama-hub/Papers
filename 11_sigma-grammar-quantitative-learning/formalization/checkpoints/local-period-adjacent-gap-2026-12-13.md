# Exact short-gap slot between adjacent framed sites

`LocalPeriodAdjacentGap.lean` proves that consecutive framed sites'
right and left marker slots are adjacent in the actual sorted plan.
Every selected slot is inside some framed site, so no slot intrudes
between those two markers. The layout then supplies the actual
intervening gap, its old literal spelling in the source parse at
the exact coordinates, and its bounded shortened spelling. This
joins the previously checked boundary and gap specifications.

Next: apply these actual old/short gap lists between the selected
(M+1) sites to the simultaneous-return theorem. Replay the two
masks in the same surrounding context and finish the distance-code
witnesses. The remaining distinguished step is to formalize the
one shortened exterior for every permutation and connect the
compact-record argument to the new degree estimate.

The smoke regression uses two framed sites separated by an entire
copy and checks that the extracted real gap is exactly that copy.
