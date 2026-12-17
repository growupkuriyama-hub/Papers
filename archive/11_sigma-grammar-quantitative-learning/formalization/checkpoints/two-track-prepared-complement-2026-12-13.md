# Exact binary complement for the explicit graph from a prepared bank

Base: PR #437. Only Paper 11 formalization changes.

The fixed machine now runs the actual layer loop, rewinds the read-only input and reloads the real target from its unary header field, resets inner scratch, and accepts exactly if the target has no path from the source. The proof verifies arbitrary space-bounded binary choices and constructs accepting witnesses. It connects reachability of the literal matrix to the reflexivized transition graph and enforces that only a valid first return can reach the machine's accept instruction. Native cases execute the whole compiled recognizer, accepting a distinct unreachable target and rejecting the reachable source itself.

The prepared bank has width W, source s, depth 0 and prior count 1. The virtual prefix bound is 2(b+1+8W)+1 before compilation. A true blank start is not included. Standard unrestricted NL=coNL further requires the source program's implicit configuration input, rather than a hidden literal adjacency matrix.

Next: instantiate bootHeader at r=4 and b=7 (payload starts at 16; odd left marker is 15). Write the missing even marker at 14 and initialize prior to one. The generic four-widening boot bound is 16(W+2)-1 for W=Length.width(n), while the prepared complement envelope with this W is 16W+17; a monotonicity argument gives completeness only, not soundness for the larger envelope. An explicit additional zero row after the boot yields width W+1 and matching prepared envelope 16W+33, which covers the boot and the actual padding writes without changing column values. Alternatively generalize the intermediate soundness bounds or sharpen the boot bound with a checked proof. Then add implicit edge evaluation and explicit whole-run timing.
