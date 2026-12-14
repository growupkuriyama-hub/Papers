# Proof integration, 14 December 2026

[Previous English and Japanese sources, PDFs and Lean proofs](https://github.com/growupkuriyama-hub/Papers/tree/a2267353b2f7153a183ca8489af7ed41995b404e/13_arity-and-positive-evidence)

Section 4 encodes an integer below the yield length by a postorder record and an offset smaller than the thickness. Lemma 5.4 uses two greedy scans to find endpoint pairs, preserving the explicit bound. Lemma 5.6 discards one possible image size at each scale. Its proof and Proposition C.1 now use the same interval comparison after Lemma 5.5. The shift by the retained prefix turns both context constructions into choices of a left endpoint. Appendix C proves the shortening, type and distribution facts about one actual change by a single induction.

The English and Japanese editions retain the exact text of the 48 theorem, lemma, proposition and corollary statements in each edition. The seven existing diagnostic scripts were rerun. Only the number of aligned displays changed, from 59 to 62. The algorithms, quantitative statements and complexity guarantees are unchanged.

## Lean comparison

From the paper directory with the toolchain and mathlib specified in formalization, run

```sh
python3 research/proof-integration-dec14/audit.py
```

The checker builds the six relevant module targets. It compares the thirteen named theorem types and their axiom lists against the original fingerprints in types.txt. The four columns give the declaration name, original dependency count, integrated count and SHA-256 of the normalized type representation with the sorted axiom list. Binder names and expression metadata are omitted. The allowed axioms are propext, Classical.choice and Quot.sound. The fingerprints were established in the four-way comparison at d5c2ac5125a68e94633eeea165ffd0b7e57942c4, before either change, after each separately and with both together. The original six edited Lean sources are identical at that revision and a226735. The integrated run matches all thirteen fingerprints.

The checker also confirms that both applications reach shifted_sites and that the previous separate paths are bypassed. The union of named Paper 13 theorems reachable from guarded_group_bound, RetainedFamily.count and DiagonalSites.actual_batch decreased from 175 to 127. This includes the starting theorems and private theorems and excludes internal names. The corresponding numbers for local_period_bound are 189 and 163. These counts describe proof dependencies. They do not measure review time. Old helper declarations remain available, and the Lean source grew. The local-period argument still uses sites, crossing and image descent. This check does not certify the entire paper or the diagnostic machine.
