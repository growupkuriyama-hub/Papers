# Exact upper-degree certificate for Theorem B

The manuscript's exponent is checked on the current word-typing and
Boolean-membership interfaces. Write
\[
  \Gamma=|G|+T+2,\qquad
  \ell_s=\lceil\log_2(4(|S|+2))\rceil,\qquad
  d_s=8(41+12\ell_s)\ell_s+6+6\ell_s.
\]
Here \(T\) bounds ordinary thickness in the original arbitrary-RHS
grammar; it does not bound the length of its shortest typed yields.

1. **Scale arithmetic.** Use \(B\le2^{\ell_s}\) in the padding and scale
   elimination inequalities. This replaces the prior use of the radix
   \(B\) itself as an exponent. The proof is in natural numbers and
   includes the small-family cases. The same bound applies to every
   radix permitted by the finite observer.
2. **Sentinels.** The upgraded representative proof counts the height,
   chosen context, padding and interchange records before applying the
   scale inequality. It proves an actual same-type distribution
   representative with length bounded by a fixed coefficient times
   \((N+T+2)^{d_s}\).
3. **One-product and minimum-ideal steps.** The arbitrary-RHS grammar
   has a positive normalization with \(O(\Gamma)\) labels and thickness
   \(O(\Gamma^2)\). The sole block product has \(O(\Gamma)\) labels and
   thickness \(O(\Gamma^3)\). The outside-piece and minimum-ideal steps
   each charge at most one additional factor of \(\Gamma\).
   The logarithmic pure-table bound is used in both steps.
4. **Lift back and charge the original input.** A retained typed binary
   parse is given a reaching context in the normalized grammar. For a
   positive yield, its distribution there is exactly its original
   distribution on nonempty factors; an empty yield uses the empty
   representative. This gives representative thickness of degree
   \(3d_s+2\) in the *original* budget \(\Gamma\). Linear rule growth
   followed by the sample and lock costs adds two degrees:
   \(3d_s+4\). The Boolean membership test and first-repeat learner
   are the same interfaces as in the qualitative classification.\n   The current manuscript charges length plus one; conversion from\n   the historical cost increases only the coefficient, by at most two.

The constants are chosen before the target grammar. The implementation
and polynomial running time of the membership test are still separate;
an evidence-cost bound is not a runtime bound. The result is an upper
bound, not a claim that the degree is optimal.

Full build, 40 warning-as-error smoke files, and full axiom audit.
See [the build log](degree-exact-2026-12-12.log). No manuscript or PDF
was edited.
