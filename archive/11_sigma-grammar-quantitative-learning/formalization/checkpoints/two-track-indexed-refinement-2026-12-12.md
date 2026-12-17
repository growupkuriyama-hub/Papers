# Indexed-to-physical refinement with explicit budgets

Base: main after PR #406. Only Paper 11 formalization files are changed.

`CommandLoop.Refines` relates an indexed state to a command entry configuration. Each physical return must correspond to an indexed transition or halt; conversely each indexed transition or halt must have a costed physical witness. Command-local shortcut acceptance is separately excluded. `Refines.compiled_iff` transfers the proof to literal binary runs in both directions, for arbitrary choices. `Refines.compiled_charged` bounds successful witness time by four times the sum of the virtual charges, with every prefix inside the work bound.

`FirstExit.sequential_inverse` splits any bounded first return from a two-component link into its two genuine first returns and the one intervening switch, each with the original prefix space bound. This is stronger than proving existence of a selected replay and is directly needed for the combined vertex selector as a command inside a loop.

The added smoke file constructs an actual two-command refinement, with an eight-binary-step accepting witness budget.

Next: package the legal-vertex selector as a first-exit command and use the graph query and arithmetic commands to refine the indexed path verifier. Then implement the survey/layer controller and implicit-graph evaluator. Neither the whole explicit-graph counting program nor the independent NL = coNL proof is complete.
