# Theorem B: explicit degree, normalization and evidence overhead

## Checked

* A nonempty parse has a path to a literal occurrence in the **original**
  arbitrary-RHS grammar. All symbols beside the path already have complete
  parses. A shortest such path has no repeated head, so the sum of its
  selected RHS sizes is bounded by the original presentation size. Replacing
  all siblings by ordinary shortest yields gives a nonempty word of length
  at most \(\|G\|\max(1,T)\) at an original label, even if \(T=0\).
* At a new binary suffix label at most one original position needs a positive
  yield. All other positions can be filled independently. Binarization
  followed by nullable elimination therefore gives a positive grammar with
  thickness at most \(2\|G\|\max(1,T)\), not a second multiplication by the
  number of binary labels. Pruning preserves this bound and gives at most
  \(8\|G\|\) labels. The executable positive rule table before pruning
  has presentation size at most \(24\|G\|\). Exactly the nonempty original
  language is preserved, over the original alphabet.
* For one block product of this normalized grammar, the number of labels is
  linear and thickness at most cubic in \(\Gamma=\|G\|+T+2\), with
  explicit observer/alphabet-dependent constants. This lemma uses the
  independently verified long-run thickness bound.
* The final evidence step costs only two degrees: if the binary
  table has size at most \(k\Gamma\) and retained representative thickness at
  most \(c\Gamma^d\), both total sample cost and total semantic-lock cost are
  bounded by a specified constant times \(\Gamma^{d+2}\). This accounts for
  the extra repeated observation and does not compound the representative
  bound with the cost of normalizing the grammar.

## Not yet checked

This does **not** certify the final \(3d_s+4\) estimate. Connect the
single-product theorem to arbitrarily cut original occurrences
without forming a suffix-augmented grammar, and sharpen the sentinel
bound from its existing coarse exponent to the logarithmic-scale
arithmetic in the appendix. The learner still uses the verified
Boolean membership interface, not a time-certified executable test.

Full build, 38 warning-as-error smoke files and full axiom audit;
see [the build log](degree-normalization-2026-12-12.log). The new
smoke file includes a nullable input with ordinary thickness zero,
a unit cycle and a positive exit through two nullable siblings.
