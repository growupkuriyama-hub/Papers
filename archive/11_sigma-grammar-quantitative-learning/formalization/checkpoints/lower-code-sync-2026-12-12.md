# Paper 11: literal-code synchronization and boundary tags

Manuscript: ef1b731257bb9bdb37cd103b7308ef0afa2b5b9f.
Working base: a3eb9272874650e1def08461661e0bedfda84200 (PR #349).

## Checked in Lean

- The blocks A = u^ell v and B = v u^ell are distinct, have the same
  length, and A is primitive. If A were a proper power of r, the long
  prefix would make ur and ru equal-length prefixes of A, hence equal.
  Cancellation then forces u and v to commute. A primitive block has
  distinct rotations and a whole base block fixes its phase.
- The three literal codewords have the asserted lengths, distinct
  tags and types e, e, k. On a nonempty source list the encoded type is
  k exactly when it contains a reduced token, provided e and k differ.
- In a literal encoded word every long-marker occurrence is designated.
  The interval lemma forces a full base block of overlap, and a nonzero
  aligned displacement puts an entire guard B in a run of A.
- If a factor contains two consecutive tokens, the designated marker
  before the second is inside the factor. Equality of two such factor
  reads gives equal start residues for their physical occurrences.
- The half-open token count and length identity hold at arbitrary
  cuts. A prefix extending through the first tag, or a suffix starting
  no later than the token offset, determines the source letter. The
  count at the token itself excludes it from the prefix.

The smoke test enumerates actual long-marker offsets in a three-word
encoding and includes a negative guard control. Manuscript files and
PDFs are unchanged.

## Resume

Use equal_factor_start_residue and prefix_recovers_token /
suffix_recovers_token to construct token lists and prove invariance.
For shared exterior contexts, a token on an exterior side identifies
the corresponding codeword. Combine this with the interior token lists
to show that equal lists force literal factor equality. If lists differ,
the source-factor lemma gives the same action and at least two distinct
letters. For arbitrary replacement, check both cuts separately and
conclude the literal splice is a valid codeword concatenation with the
required source list. This exchange, grammar size/thickness accounting,
and the final lower-bound statement remain open in Lean.
