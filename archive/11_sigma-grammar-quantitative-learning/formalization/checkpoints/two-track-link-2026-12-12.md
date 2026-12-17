# Verified linking of binary tape macros

The fixed linker relocates the first and second control tables into
disjoint ranges. Upon the first exit, one instruction chooses the
continuation from the exit-control result, preserving both heads and
the entire tape. It is important to use the *first* exit: a padded
standalone terminal trace must not accidentally run part of the caller.

- `first_exit_of_completed` extracts the first exit from any padded
  complete trace whose done states are stable.
- `linked_binary_replay` checks the handoff with the actual compiled
  binary program.
- `link_accepts_cases` proves the converse for all physical choice
  words: acceptance is either explicitly before the handoff or follows
  a first exit and subsequent caller acceptance.
- `linked_counter_accepts_iff` eliminates the first branch for the
  deterministic arithmetic macro and identifies the unique caller
  input state. The smoke test accepts after ordinary increment and
  rejects after wrapping increment by selecting different call sites.

The full class theorem remains outside this checkpoint. The next
specific work is repeatable counter invocation for input-head
indexing, then workspace initialization and the graph-edge evaluator.
The main paper and both PDFs are unchanged.
