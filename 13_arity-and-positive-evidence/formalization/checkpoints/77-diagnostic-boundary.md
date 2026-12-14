# Checkpoint 77: path criterion, algebra and finite diagnostic algorithms

Manuscript eba36a2d71f91c1d87789194d2d67562c5e8165f. Verified base #555.

* Lemma 3.1: arbitrary faithful finite right action. A word is transient
  exactly when its path stays in the distinct mergeable pair graph.
  The (F) test is equivalent to lack of internal letter branching.
  For the bounded cover, each unbranched SCC segment has a short entry,
  a power of one short return, and a short partial turn. An SCC exit
  strictly reduces the number of vertices reachable from the current
  pair, yielding one fixed bounded regular cover.
* Lemmas 3.2 and 3.3: exact minimal-idempotent and local-group criteria,
  finite-monoid all-units fact, restricted safe ideal, bounded regular
  cover outside it, and exact exponential family with equal word types.
* Proposition 9.2: executable finite table check with the proved
  polynomial debit in table dimensions; two noncommuting words each
  of length at most 2|S| on failure. Corollary 9.3: recognized-language
  family invariance, reduction to separate tests, and an actual
  restricted test for explicit finite acceptance columns.
* Proposition 9.1: exact pair branch condition and 400|Q|^2|A| table
  operation bound, explicit DAG reductions with register bounds and
  inductive-counting interface. The general NL=coNL standard-machine
  bridge is separate (not claimed proved here).
* Exact size of a compiled ordinary/reduced grammar: each passing test
  reads literals bounded by the longest datum, and all variable counts
  are explicitly charged. Fixed-cap aggregate time still open.
* The 33 diagnostic support modules are a new import closure of the
  frozen Paper 11 revision (only import paths changed); the main P11
  snapshot and the other paper are untouched. See local provenance.

Target build and smoke passed. Full standalone audit and remote tree
verification are required before main.
