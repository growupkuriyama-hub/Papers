# Checkpoint 238: common short-change bound and actual consecutive batches

Source target: bilingual TeX at `ed4ea097`, PDFs at `e71f91d5`.
Compared with `44a86c4a`, the introduction adds the explicit
pigeonhole motivation and a question introducing regular tests. The
period, degree and comparison sources are byte-identical in both
languages; the Stage-5 statement checker confirms all nine period and
degree statements in each language are unchanged.

* The common short-change argument after Lemma 5.5 is now kernel
  checked on real parses. `prefixed_display_length` charges each actual
  replacement once, including its front power, and each shortened gap
  once. The arbitrary-prefix budget is the printed
  `siteQuota S * (F+H₀)`, not the older separate shift budget.
  `common_short_changes` constructs a nonempty aligned `WindowChange`
  for each actual prefix and applies the image floor there. Only after
  transporting its type does it drop the first power by absorption.
  `TypedLengthDist` retains type, distribution and length separately:
  the manuscript's typed equivalence includes type, but bare
  `WordDist` does not. The proof does not strengthen the ambient floor.
* The local-period route now invokes this common proof through the
  literal `guarded_group_bound`; the existing cutoff and parameters
  remain unchanged.
* In Appendix C.1, `literal_consecutive_replay` builds the draft's
  start-to-start interval with the first piece wholly unchanged.
  `consecutive_replay_certificate` connects the actual parse change
  to the typed same-length normalization, the exact cut offset, and
  the positive debit. It only assumes commutation at two observed
  distances, never a difference of distances. `retain_consecutive_half`
  selects at least half of exactly `(n-1)/(m+1)` full batches by original
  interval width; consecutive half-open intervals may share an endpoint.

The new diagonal pieces still need to replace the older batch-family
caller in the final minimum-image and degree proof. The printed degree
already has its earlier verified proof. Proposition 9.2's independent
standard-complexity reproof remains separate.

Focused builds for both new modules and the nested-window route,
five associated smoke files (including a real one-edit parse, an
unequal-distance batch, and a check that a discarded front can overrun
the budget), seven named axiom checks with no `sorryAx`, and all 211
vendored snapshot hashes passed. This is not a report of a full
clean-suite pass.
