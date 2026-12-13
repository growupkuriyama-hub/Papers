# Checkpoint 20: close Lemma 4.4 on an actual postorder trace

- The trace visits every original node exactly once. The exact debit
  schedule is the concatenation of the children's schedules in index
  order followed by the parent debit. Its type records a genuine
  one-subtree reset at each step in a well-formed ordinary parse, not
  merely a decreasing sequence of natural numbers. Observation tests
  are deliberately not required on intermediate trees.
- The weight equation at each edge gives the local debit from
  checkpoint 19. Every numerical level is exactly an actual saving
  in the trace (or the initial zero), and vice versa. Thus the
  distinct-level bound and the greatest-level assertion of part (b)
  apply to an actual sequence of resets, including zero debits.
- An overlay marks a disjoint frontier. A fixed node discards any
  lower marks. When processing one child, only earlier siblings
  can be fixed and counted outside its subtree; their combined
  ordinary shortest weight is at most (T). Induction gives mass at
  most (HT) in each emitted overlay. A start context always plugs
  the materialized overlay into an ordinary derivation.
- The recursive height used here is reached by a path in the
  concrete run annotation, so its bound follows from Lemma 4.2.

The branching smoke fixture distinguishes the actual left-to-right
visit schedule `[0,1,0,1]` from the reversed sibling order. The
root's zero-cost replacement case is still represented as a visit
in the separate elementary examples.

Next: regularize residues componentwise in a fixed layout of
the collected run heads (Lemma 4.5). Compare head exponents using
the two ordinary/joint type morphisms and Lemma 4.1, and derive
the required original occurrences from the disjoint runs with
unchanged marked copies. The geometric packing/collection and the
full multi-slot polynomial bound are not yet claimed.

Standalone result: sixteen smoke files and 135 audited declarations;
no `sorryAx` or warning.
