# Checkpoint 182: compute source job fields on the real bank

Source `86e202a2`. No manuscript changes.

The controller takes an actual saturated predecessor of the output
row, initializes three scratch fields using real copies, and splits
the resulting row and output label with two physical divisions.
It retains the original row and label (including row zero) so the
following branch can check terminal and reserved cases. The bound,
return heads and preserved frame all concern the same first-exit
trace. No positive-row or nonempty-alphabet assumption is made by
this stage beyond a positive source state count.

The three numeric regressions cover a zero row, a regular label
and a reserved label. The arbitrary register statement follows from
the physical first-exit proof, not finite testing.

Next: select the source call by guards on these decoded fields.
