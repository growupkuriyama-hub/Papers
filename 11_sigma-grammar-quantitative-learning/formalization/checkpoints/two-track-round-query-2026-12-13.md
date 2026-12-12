# One initialized physical query of the next reachability layer

Base: PR #433. Only Paper 11 formalization changes.

roundCheck ties the physical reset to the returning edge census, so the caller need not initialize the inner scratch registers. Given the true previous layer count, a return is possible exactly when the guessed bit agrees with next-layer membership. At any actual return the five live outer columns and the same-width bank are preserved at the odd delimiter. The native test starts with dirty inner scratch, verifies both correct outcomes and rejects both wrong ones.

Decrement/borrow, increment and copy contracts for the live outer query, round total, depth and prior total are also verified using the existing physical arithmetic interface. Next: a dispatcher which decrements querySlot, chooses the guessed bit, calls roundCheck and increments roundSlot only on a certified true response, then repeats. Compose the layer transition and blank start and evaluate the implicit graph against the original input as separate checkpoints.
