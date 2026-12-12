# Common minimal-ideal word and signed-sum selection

This completes the common-alternative stage of revised Appendix C.

- `LocalPeriodAlignedInterior.lean` extracts (B) complete copies
  inside the actual subtree of any sufficiently long framed
  occurrence. Its remaining strips and the outer literal fringe
  join to give full powers on the two sides. The strictly shorter
  cell alternative is transferred through those powers without
  changing its minimal-ideal idempotent type.
- `common_minimal_sites_in_lots` constructs the common word, not
  just its conditional transport: one actual site per long lot,
  a dense group with one label/type/phase, one shortened alternative
  at one grouped member, and that same alternative replayed at any
  subset of the ordered disjoint group. The framed spelling agrees
  at every site. All gap words in this batch replay stay unchanged.
- `LocalPeriodSignedSums.lean` checks the (3^j) bound on forbidden
  signed values, injectivity of subset sums after an allowed choice,
  the (1+2|F|) exclusions per selected site, and the greedy
  (M+1)-site selection. The final selection theorem uses only
  a distance-code oracle on a fresh set of (M+1) sites and
  constructs (m) valid codes with distinct subset sums. It does
  not assume simultaneously realized codes or superincreasing weights.
- Smokes exercise a signed difference, avoidance preserving
  distinctness, and actual coordinates in a word power.

Next critical path:
1. Realize the common contexts for the distance-code oracle.
   At each framed site, preserve its two old fringe pieces when
   independently shortening a gap. One construction is to mark
   actual unchanged leaves in those fringe pieces (at most
   (2|A|) per site), then pack them with the raw sites and use
   the independent seed/gap masks. Verify the *aligned* gap, not
   just the larger raw gap between two marked subtrees.
2. Apply the verified simultaneous returns, distance-code algebra,
   and signed choice to these actual witnesses. Provide the one
   accepting common exterior for all permutations.
3. Instantiate the compact cut record and existing
   `Interchange.record_count` at balance (t-1) for (3t)
   pieces, showing that an exchange of unequal enclosed sums
   contradicts the positive-power period test. The weighted
   binomial and quantitative final arithmetic are already checked.
4. Only then assemble the revised Lemma 5.3 and degree 30.
   The general fixed binary-tape `NL=coNL` extension remains
   a separate unfinished effort.

No TeX or PDFs are edited.
