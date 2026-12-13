# Checkpoint 23: clipping periodic stretches and bounding usable copies

- A substring of a positive block power splits into a left partial
  copy, aligned full copies, and a right partial copy. The partial
  copies each have length strictly below one period. The proof also
  handles zero aligned copies and empty substrings. Clipping keeps
  one full copy when one is present; a positive substring stays
  positive and the retained length is bounded by three periods.
- For an actual reset alignment with old components lying inside
  given block powers, group consecutive old literals and clip each
  group. Inserted components are kept verbatim. The resulting
  concrete words have total length at most `M + 3D(M+d)` for
  inserted mass at most `M`, period bound `D`, and `d` components.
- In a single original run of `n` copies, donor stretches lying after
  the first four copies and before the last copy can claim aligned
  copies only from the half-open index range `[4,n-1)`. Disjoint
  stretches claim disjoint copy ranges. For their total moved count
  `m`, this gives `m ≤ n-5`; the enlarged head of length `m+1`
  copies occurs in the original run with at least four copies left.
- The smoke test uses a two-letter block and two disjoint stretches
  with different cut phases. It checks their retained contents, the
  enlarged head, and packing from a substring of the original run.

Remaining for Lemma 4.5: `Pack` alone asserts no language membership.
Use the local typed distribution moves on the actual word, preserving
the marked copies and tracking distinct heads across run boundaries.
Then construct a common layout for equal records before applying the
already verified comparison and counting theorems.

Standalone check: 19 smoke files, 165 axiom audits, no `sorryAx`.
