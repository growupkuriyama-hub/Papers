# Checkpoint 191: exact geometry and short common contexts

Source `86e202a2`. No manuscript changes.

- Lemma 2.4(a) is aligned to **every valid derivation address**.
  The actual frame is recovered at that address, its root tape
  matches the tuple-context token string, and each component is
  recovered by the exact positional slice. Intervals are nonempty,
  in range, ordered and separated by a positive gap. This is not an
  arbitrary factor occurrence chosen after seeing the output word.
- In (b) every rule writes at most rule thickness, by an actual
  rule-use tree. Both bounds between ordinary thickness and rule
  thickness had already been checked with label trim in checkpoint
  169; this letter bound needs no nonadjacency hypothesis.
- In (c) one short common context per label works for every
  derivation of that label, independent of types. The context of
  the initial label is exactly the one hole. Label trim is explicit.
- The printed rule-only trim still admits the checkpoint 169
  counterexample. The manuscript was not changed. A formal pruning
  remedy, or a corrected trim clause in both editions, is separate.

The positional regression checks two different component lengths,
a strict internal gap, and exact list slices at the computed offsets.
