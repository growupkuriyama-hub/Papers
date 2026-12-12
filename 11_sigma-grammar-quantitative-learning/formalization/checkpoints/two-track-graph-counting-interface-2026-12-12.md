# Exact physical edge calls and the indexed census interface

For the concrete encoded adjacency graph, the existing indexed
census can use a total labelled transition: an unavailable arc
returns to the current vertex. The resulting added self-loops
cannot create a new reachable vertex.

- `encoded_graph_counting_iff`: exact equivalence between a run of
  the existing indexed census and nonreachability in the explicit
  Boolean graph. The arc oracle is equality-or-adjacency.
- `compiled_graph_edge_call_iff`: the reusable physical graph query
  has an exact bounded first exit and passes the observed data bit
  to an arbitrary nondeterministic caller. Choice symbols during
  the query cannot change its output or cause early acceptance.
  Other than chosen arithmetic temporaries, all live columns and
  outside cells survive.
- Regressions cover both observation branches, a denied caller
  choice, and the relation between a missing labelled arc, its
  self-loop fallback, and indexed census correctness.

## Remaining work (do not conflate the two models)

1. For the explicit graph word, store live vertices separately from
   query temporaries, compile bounded binary guesses and comparison
   against N, then compile the indexed census command graph with
   reusable physical edge calls (identity arc is a separate branch).
2. For the full standard-work-tape theorem, the previous
   `CountingUniformController` uses the packed **implicit**
   configuration graph, not a physically available dense adjacency
   matrix. Connect a verified transducer/virtual input layer, or
   compile its local packed edge evaluator directly.
3. Prove arbitrary-branch soundness, completeness and the uniform
   logarithmic bound for the entire final machine.

The numbered results of the word-only manuscript were already
checked on their stated interfaces. No manuscript/PDF changes.
