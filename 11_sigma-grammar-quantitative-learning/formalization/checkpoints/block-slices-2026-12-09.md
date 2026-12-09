# Block-slice and suffix-split verification

The checked interface is an already-positive binary CFG, including
unit rules. The output language is represented by a positive binary
CFG even when the transducer erases single input letters or entire
raw subderivations.

- **Exact product.** `Product.nonempty_output_iff` is per cell, with
  no reachability restriction; terminal, unit and binary rules
  project to actual raw parses. A dropped child must have a silent
  run between the specified states. The cell count is exactly
  `N * Q^2`; `CFGProductSize` counts all three rule classes.
- **Finite slicer.** Observable modes are unread fixed prefix,
  a literal buffer of length less than the block width, and unread
  fixed suffix. The suffix switch consumes the first suffix letter.
  No epsilon-input transitions are needed. Literal expansion is
  unique at positive width and `slice_substitutable` transfers
  typed substitutability to the complete slice language.
- **Exact four-mode cell test.** `long_cell_iff` identifies the
  required literal head, a trailing short buffer inside the core,
  the actual literal tail, and the one raw length residue.
  It does not specify the type of the input or output.
- **Ordinary thickness.** Freeze a literal head and tail of total
  length `4E+1`, where `E` bounds the block width and fringe
  lengths. The finite length meter gives a shortest framed parse
  of height at most `N * ((4E+4)D)^2`. Its output has one dummy
  letter per raw letter and cannot silently drop an input subtree.
  At each depth, at most `4E+1` long nodes touch protected
  letters. A positive saving on any `D` disjoint unprotected
  long nodes would have a nonempty consecutive sublist whose
  savings are divisible by `D`. Replaying their actual alternate
  parses preserves both literal fringes and the residue, contradicting
  shortestness. The resulting bound is
  `max (4E) ((1+2*(5E)*N*((4E+4)*D)^2)*T)` on each productive cell.
  A separate input-length observer is used for the height bound,
  rather than bounding height by counting nested mark profiles.
- **Suffix split.** Width one with empty fixed head deletes a
  prescribed suffix, even at noninitial labels. The same bound uses
  the original fixed upper fringe scale `E`, so nonempty suffixes
  of length greater than one are allowed.

This is progress inside Theorem 7.1, not a ninth complete numbered
statement. Next: lift from raw nullable grammars if needed, add short
pure representative alternatives and prove preservation of the slice
language, then finish the factorization-forest and minimal-ideal
steps. The English and Japanese manuscripts are not edited.
