# Independent audit of the full cyclic upper proof

**PROVED repair.** A length-maximizing path does not in general
choose the child with the greater seed count. The last path vertex
with more than \(r^2N\) seeds therefore need not have
\(O(r^2N)\) seeds. Replace this stopping criterion by length.
The established seed-count bound implies that a subtree with at
most \(r^2N\) seeds has length at most
\[
H=(r^2N)(rN+2)T+T.
\]
If \(n_B\le H\), the polynomial reduction
\(n=O(B_{\rm ar}N^2)(n_B+1)\) applies directly.
Otherwise follow max-length children and stop at the last node
above \(H\). The last node still contains at least \(r^2N+1\)
seeds, while its length is at most \(2H+1\) because normalization
makes pure derivations binary and of local cost at most one.
This meets the repeated-seed and bounded-terminal-code needs
simultaneously, retaining the factor-two recurrence. Use the
same repair in subsidiary proofs if they retain the earlier
seed-count stopping argument.

The remainder of the audit found no gap in the following checks:

- The opposite-parity short choices at incomparable exceptional
  heavy nodes can be substituted simultaneously and independently.
  Both flips cancel and both strictly shorten; hence exceptional
  nodes lie on a single path. Removing their deepest path plus
  first-colour seeds' paths leaves an earlier, disjoint external
  seed for each surviving seed's colour.
- Supported commutation differences are supported by the longer
  relation after the algebraic rewrite: stripping the common
  \(a^p\) reveals a shared application, and divisibility by \(r\)
  ensures the stripped constant maps agree. The gcd step never
  assumes support of a newly padded composition.
- In the guarded equality the exponent on the right before
  stripping is \(p_i d+E-D_0=k_i d+L_i+s'_i\ge0\). A nontrivial
  cancellation occurs only when \(p_i=0\). Thus genuine support
  comes from the original shared application, not from padding.
- The potentially huge gap in the reaching application is encoded
  by a numerical \(V_*\), not copied into displayed trees.
  The first greedy quotient is bounded by \(O(B_{\rm ar}N^2)\);
  later ones are polynomial by the factor-two recurrence and
  short additive error. The explicit last remainder is smaller
  than the polynomial bottom code value.
- A nonterminal footprint meeting the marked designated path is
  a suffix or an interval, omitting at most one plug subtree.
  Endpoints inside pieces need matching code indices and depths,
  and an off-path hole needs matching piece and local address;
  these items suffice to preserve all fixed syntax. The splice
  is grammatical, its arithmetic success criterion is in one
  fixed application, and all compared subset sums lie below
  the supported period.
- The proved pure representatives apply along the first-reset
  and influential-ground-child paths. Delete repeated typed
  pairs before replacing short ordinary ignored operands and
  then substitute pure reps by distribution congruence, not by
  claiming the resulting short representatives are raw yields.

This audit concerns the cyclic upper theorem, not the still
separate noncyclic lower classification.
