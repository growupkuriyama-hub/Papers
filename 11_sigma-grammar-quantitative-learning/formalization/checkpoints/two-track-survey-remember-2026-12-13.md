# A physical survey inclusion counts a real walk and remembers the tested bit

Base: PR #427. Only Paper 11 formalization changes.

A successful inclusion on the prepared wide bank certifies a bounded walk, increments the count once, runs the exact edge or target query, and conditionally persists the outcome as OR with the accumulated flag. The proof covers arbitrary first-return choice words, preserves all other odd columns, and constructs bounded physical witnesses with an explicit step bound for every valid walk. It verifies the one-cell handoff between the odd delimiter and payload, and the two input-head conventions for the two modes. The smokes check failed reachability, both target outcomes, a real edge observation, and retention of a previously set flag.

The abstract edge predicate's flag at the exact previous count is next-layer membership; self-loops from the normalized input make the source case automatic. The target survey at the exact count has flag false iff the target is outside the layer.

Next: compose the physical inclusion into a four-site count-and-test scan (decrement, include, compare previous count, observe accumulated flag). Reuse the count-only ordinal induction and the exact shared-bank arithmetic interface. Treat subroutine acceptance carefully: the edge lookup has internal arithmetic controls which can accept on contrived unreachable states, so a global NoAccept proof by inspecting its entire transition table is not valid. Either prove absence of direct accept by exact reachable first-return traces, or sanitize internal raw acceptance into rejection, with an equivalence of valid first exits. Then implement checked rounds, blank initialization and the implicit graph evaluator.
