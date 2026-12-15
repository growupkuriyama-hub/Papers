# 272 — Corollary 2.10, quadratic-state graph pipeline

Stage 9, source checkpoint 88ce714; main manuscript/PDF unchanged. Together
with 267–271, this verifies the recognizing-morphism independence and the
stated per-test graph bound in the same indexed-storage operations model
used by DiagnosticSupport. Graph construction uses one directed entry per
letter; the filtered reverse rows are obtained by checking SCC IDs of the
second coordinates and have no more entries than the unfiltered rows.

The run certificate retains both pairs of Kosaraju DFS traversals, the three
marking traversals with their actual seed lists, the exact mark tables, and
the final metered scan. Included in the charge: storage initialization, row
enumeration and scattering, seed scans, finishing-order reversals, SCC
label writes, DFS, and the labelled scan. The combined proof gives
200 (n^2+1)(a+1), hence at most 800 n^2 a when the alphabet is nonempty.
The explicit construction charge budgets indexed table/adjacency operations
per vertex and edge. This is a reference graph-operation model, not a
wall-clock result for evaluating the extensional Lean store functions or a
binary-tape simulation. The underlying test notion is the failure of (F)
for the supplied test, not all fibres or unrestricted global mergeability.

`regular_test_fibre_quadratic` connects the output to the precise restricted
fibre predicate using the three-block equivalence; the complete DFA only
needs to recognize the given test on positive words. The proof does not
force the DFA to reject the empty word to use that equivalence. An empty
alphabet has no positive block witness and can separately be rejected as a
failure candidate without the nonempty-alphabet bound.

Lean 4.19 warning-as-error passed for the module and smoke file. Regression
checks opposite orientations for a reset edge crossing the SCC barrier.
Named axiom checks (five theorems) contained no sorryAx. Full fresh package
build and current bilingual coverage audit remain to be recorded. Next:
Stage 9 learning and Boolean-emptiness changes, not another regular-test
variation unless the full audit finds a gap.
