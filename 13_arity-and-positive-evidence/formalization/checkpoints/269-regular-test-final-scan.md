# 269 — Regular-test final labelled scan

Companion to checkpoint 268 (the Stage 9 proof of Corollary 2.10).
Formalized that start reachability, directed acceptance separation, and
the filtered diagonal mark are constant on each square SCC. In particular,
for a reset at a different vertex of this SCC, a walk to the old vertex,
then its reset, then a walk back induces a reset of the required orientation
at the new vertex. Thus we can scan the two internal labels directly at
each admissible vertex; a separate propagation pass is unnecessary.

The executable final scan takes graph mark tables and component IDs as
inputs. Its correctness depends on exact marks and an exact SCC labelling,
not on closure under merely some of the DFA's transitions. The finite
complete alphabet must be listed without duplicates. Smoke tests passed:
two parallel internal labels accept, one internal label does not, and a
missing admissibility mark cannot be replaced by branching alone. Lean
4.19 warning-as-error and the named axiom audits passed (no sorryAx).

Still open for this corollary: establish the marks from the materialized
square and the SCC-filtered reverse adjacency; reuse the previously verified
DFS traversals and charge construction, traversal and final scan. The existing
TransitionLinearDecision pipeline is not this decision procedure; its
unrestricted mergeability table does not implement the new reset test.
