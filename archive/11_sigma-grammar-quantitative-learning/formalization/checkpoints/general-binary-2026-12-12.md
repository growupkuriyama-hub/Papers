# General CFG normalization for the word classification

- **Checked.** Each arbitrary literal right-hand side is split into a
  chain of private suffix labels, one entry unit rule and one final
  empty rule. Different productions do not share their suffix labels.
  A letter wrapper is created only for letters occurring in a rule.
- **Checked.** Folding the chain yields a derivation of the original
  right-hand side. Expansion and folding agree at every old label
  (not just the start). This includes empty right-hand sides, unit
  cycles, multiple starts and unproductive symbols. No alphabet
  extension is used.
- **Checked.** The presentation size is at most eight times the
  original rule-plus-symbol count. On a nonempty language the ordinary
  thickness after conversion is at most the original presentation
  size times the maximum of one and the original thickness. At a
  productive suffix, shorten the yield of each old constituent
  independently; nullable constituents may still yield epsilon.
- **Checked.** Under (F) the total characteristic-sample and semantic
  locking costs are bounded by one polynomial in the original size
  and thickness for arbitrary finite CFG presentations. This uses the
  existing correct-membership interface for the learner. The older
  binary bound is applied at (10(\|G\|+T+2)^2), not claimed to equal
  the sharper degree in the manuscript.

Lean 4.19.0: full build, 36 warning-as-error smoke files and full axiom
audit (no `sorryAx`). The new smoke file checks a mixed RHS with
nullable/recursive children, unused letter wrappers, and an empty
production table with a start. See [the build log](general-binary-2026-12-12.log).
No manuscript or PDF is changed.

**Next:** Connect the literal lower-bound witnesses to the finite binary
table and instantiate the typed representative lower bound at an
initial label. The exact improved exponent and polynomial-time
executable learner are separate remaining tasks.
