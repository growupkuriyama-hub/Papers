# Word classification: binary representatives and qualitative Theorem B

## Verified

1. **Literal witness bridge.** The finite witness grammar is represented as
   an ordinary list-RHS CFG on two finite families of depth-indexed labels.
   Every used head and child is in range. Translating and folding parsed
   right-hand sides preserve the language for both choices of initial label.
   The translation does not increase presentation size or ordinary thickness.
2. **Binary representative lower bound.** Binarization gives size \(O(n)\)
   and ordinary thickness \(O(n^2)\), for fixed codewords and the same
   alphabet. The typed refinement contains an initial label deriving the
   full witness. Its only same-type distribution representative is the
   witness itself: the empty context forces membership, and its output
   fibre has one word. Its length is at least \(2^n\).
   The strict inequality against every fixed polynomial majorant is
   proved with integer arithmetic, not an unverified asymptotic assertion.
3. **Binary representative upper bound.** Prune first so the number of
   surviving nonterminals is bounded by the number of rules. Lift an
   arbitrary retained typed parse into this pruned grammar, preserve an
   actual reaching context, obtain the short representative there, and
   transport its distribution back to the original language. No ambient
   finite set of unused names occurs in the bound.
4. **Qualitative Theorem B.** The three clauses are equivalent:
   the commutative-fibre condition, a uniform polynomial representative
   bound for binary CFGs, and polynomial characteristic/semantic locking
   evidence for arbitrary finite CFGs. The positive direction uses the
   actual word reconstruction and its first-repeat learner; syntactic
   stabilization of the grammar code is proved. The converse disproves
   every claimed bound even for arbitrary set-driven operators on the
   two literal witnesses. The existing arbitrary-learner exclusion still
   gives the corresponding finite-witness locking lower bound.
5. **Corollary 6.1.** The semigroup-level polynomial-evidence boundary is
   LG. For a non-LG semigroup the negative construction works on every
   alphabet of size at least \(|S|+1\), not just one example alphabet.

## Not claimed

The membership test used in the assembled learner is the existing
correct-Boolean-membership interface, instantiated by classical
decidability for the qualitative theorem. The executable word
reconstruction/membership routine and its polynomial runtime are
still separate tasks. The proved polynomial does not claim the sharper
numeric exponent in the manuscript. The transducer degree, table-input
certificate, transition-input NL bound and optional companion transfer
are not resolved by this checkpoint.

Lean 4.19.0: full build; 37 smoke files with warnings as errors; full
axiom audit without sorryAx. The new smoke file checks both finite
binary witness starts at depth two and instantiates the evidence
equivalence on a concrete two-letter alphabet. See
[the log](binary-rep-classification-2026-12-12.log).
No manuscript, PDF, archive, or other paper was edited.
