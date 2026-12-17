# Paper 11: source-factor parser for the fixed-alphabet lower bound

Manuscript: ef1b731257bb9bdb37cd103b7308ef0afa2b5b9f.
Working base: 0213e44c70058ce1c311a00cd01d409508d0a1f3 (PR #348).

## Verified

- Implements the five manuscript transition schemes as a partial function,
  with undefined transitions on an empty stack. Every step strictly
  decreases the weight. The frame invariant holds on every reachable
  stack, and an explicit inverse restores the previous stack for each
  successful step (including the opening/closing ambiguity).
- A complete task word has the exact domain and value claimed on all
  shaped stacks. If it tries to begin by popping a marker, it cannot
  finish the needed child/closing sequence.
- Successful task runs either see a complete initial task word and then
  continue on the tail, or keep the corresponding outer marker above the
  tail. This first-passage analysis proves the recognized language is
  exactly the source language of Lemma 4.1.
- Common endpoints imply the same partial action on every shaped stack
  and thus on every reachable stack. This includes equality of the
  domains, not just equality of the successful outputs. If the words
  differ, each contains at least two distinct letters, so single-letter
  powers (including the empty word) can agree only when equal. Shared
  source contexts therefore give identical contextual distributions.
- The all-full source word is the unique source word with no reduced
  call and its length is exactly 3*2^n-2.

## Resume

For Theorem 4.2, start the fixed-alphabet code certificate: verify the
primitive block and designated long marker, then the exact half-open
cut residues and token identification. Connect the arbitrary-cut
exchange to LowerSourceParser.substitution and to the previously
verified output-fibre exclusion. Do not infer the physical code's
substitutability from the source proof alone.

Only the Lean files changed; both manuscripts and both PDFs are intact.

A candidate simplification for the primitive-block step, not yet
formalized: if A = u^ell v = r^m with m >= 2 and the prefix u^ell is
at least |u|+|r| long, then both ur and ru are prefixes of A. For ur,
r is a prefix of u^(ell-1); for ru, u is a prefix of r^(m-1). Both
prefixes have equal length, so ur = ru. Hence u commutes with A and,
by cancellation, with v. This can avoid a gcd/word-period argument
in the Lean certificate. Check the length and cancellation steps
explicitly before claiming the primitive-block result.
