# 271 — Exact DFS marks for the regular-test scan

Stage 9, Corollary 2.10. Connects the verified DFS run relation to all
three admissibility marks: ordinary start reachability, reverse
reachability from ordered accepting/rejecting pairs in the square, and
reverse reachability from the diagonal in the SCC-filtered square.
The restricted path proof identifies admissible paths with exactly those
words whose second coordinate stays in its original DFA SCC.

Lean 4.19 warning-as-error, smoke examples and named axiom audit passed.
The regression distinguishes a permitted reset edge from a diagonal
edge that exits the second coordinate's SCC. No sorryAx. No TeX edits.

Remaining for the time claim: explicitly build the raw rows and filtered
reverse rows using the two computed SCC labellings, then verify and sum
the construction, DFS, label and final scan charges. The proof here
takes exact adjacency rows and exact ordered seed lists as inputs.
