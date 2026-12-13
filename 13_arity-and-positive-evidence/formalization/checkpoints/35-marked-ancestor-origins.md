# Checkpoint 35: count marked ancestors by actual letter provenance

- The root yield is tagged with the child-index path of the
  production writing each letter. Erasing the tags recovers the
  original word; every tag and all of its prefixes are valid
  addresses in the concrete derivation. This does not use
  nonterminal names or assume siblings occupy contiguous substrings.
- Mark positions are looked up in that precise original array.
  The union of the tagged paths' prefixes counts each ancestor
  once, and each prefix chain has length at most the parse height.
  This yields at most (M_{mk} H) marked ancestors on the actual
  tree and the root is marked for a positive original word.
- The regression uses a genuinely interleaved two-child yield.
  Two marks at the same child cost only one shared ancestor
  chain; marks at different children count both paths.

Next: relate a distinguished subtree's open-component tape to
the same origin paths so a node outside the marked set passes
the precise AvoidsMark premise of the subtree bound. Enumerate
the maximal unmarked children and charge their yields plus
local literal lengths at marked nodes; conclude (B). The NFA
construction and the overall Theorem 2.4 are still pending.

Standalone: 31 smoke files, 259 audited declarations, no sorryAx.
