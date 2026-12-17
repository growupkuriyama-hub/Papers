# Paper 11: retained word-CFG evidence checkpoint

Manuscript: `ef1b731257bb9bdb37cd103b7308ef0afa2b5b9f`.
Working base: `b3270d632674e29b95a70af968d272ba8cd7884b`.
This is an internal Lean checkpoint. No English/Japanese TeX or PDFs were changed.

## Checked

- Theorem 3.3: refine every empty, letter, unit and binary rule by its
  yield type; discard unrealized and unreachable labels; lifting and
  erasing derivations preserve the language. Retained typed yields share
  a real accepting context, hence a distribution. Select the actual
  shortest same-type distribution representative and take the maximum
  of their lengths, allowing a representative that is not itself a
  yield of that nonterminal.
- The shortest dependency forest starts at **all** retained initial
  labels. Its stored incoming edge includes a rule and a child slot.
  Its semantic exterior length is bounded by the shortest distance
  times the representative length bound, and the child reference
  datum is literally the observation of the parent rule.
- The sample is the finite union of initial representatives and
  filled-rule sentences. Every allowed finite enlargement triggers all
  required shared-context merges; induction on grammar derivations and
  direct reconstruction soundness prove characteristicity. The count
  is at most the number of retained initial labels plus retained
  rules. Every datum has cost at most the retained-label count plus one,
  times the maximum of one and the representative thickness.
- Lemma 3.5: restricting initial types generates exactly the output
  slice and preserves positive-word substitutability. The characteristic
  and locking exclusions apply to arbitrary eligible operators and
  learners, respectively.
- Proposition 3.4 (partial): the first-repeat/rejection learner is
  instantiated with the word reconstruction. A correct Boolean
  membership interface suffices for syntactic convergence and for a
  lock of cost exactly sample cost plus its cheapest observation.
  The bounds also compose with the sample cardinality and per-datum
  cost. No executable word reconstruction, membership or update-time
  assertion is made.
- Theorem 5.2 (partial): the verified (F) representative bound for
  nullable binary CFGs now bounds the exact statistic used in
  Theorem 3.3. The improved manuscript exponent, arbitrary-RHS
  binarization, explicit raw-to-retained production counts, and
  fixed-alphabet necessity are not covered here.

## Resume

Next: connect the abstract membership interface to a verified finite
factor reconstruction and a word-span chart. Keep correctness separate
from a complexity proof. In parallel mathematical priority, bound
retained rule counts by the original presentation size with a
typing-dependent constant, then close the qualitative positive evidence
bound; the fixed-alphabet lower bound still needs the guarded
pushdown/synchronization argument.

The smoke grammar has two starts, nullable binary siblings on both
sides, unit cycles, and a fresh empty output type separated by filtering.
See the build log for the full smoke and axiom audit counts.
