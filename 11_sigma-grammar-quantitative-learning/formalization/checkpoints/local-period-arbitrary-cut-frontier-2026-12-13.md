# Shortening and independent replay at arbitrary cuts

In the revised proof of Lemma 5.3, the paragraph “Cutting an
interval” needs actual derivations even when an endpoint is not a
subtree boundary.

- `CFGIntervalFrontier.lean` builds the frontier of a finite set of
  absolute cuts by following only parse paths with a cut strictly
  inside their span. Every remaining slot has a before/after
  derivation at the same nonterminal. No slot straddles a cut.
  The replay theorem returns a real positive binary derivation for
  **every** choice of shortened slots, using the original coordinates
  for decisions. At most (1+h c) slots are present for (c) cuts
  inside a parse of height (h).
- `CFGIntervalReplay.lean` proves a gapless ordered tiling and
  splits it at both endpoints of any half-open interval. The parts
  retain their exact original widths and spell the original word.
  It separately switches shortening on or off in the left exterior,
  interior and right exterior. Each short slot has length at most
  (T), and the two-cut total of all short slots is at most
  ((2h+1)T).
- `CutFrontier.filter_between` checks independence with more than
  two cuts: adding cuts outside the open interval does not change its
  slot list. Therefore the same local bound is available inside each
  of finitely many disjoint intervals on a shared replay frontier.
  The new smoke file exercises non-subtree boundaries, the two
  complementary masks, and extra cuts on both sides.

Still needed: apply these facts to the long lots and derive the
identical-type/offset alternatives and short codes. In the counting
part, the exact cut-record swap and distinct-subset-sum enumeration
remain open. The overall new period and degree-30 bounds are not
yet claimed.
