# Exact pure gap words and the common context of two single-site edits

- `LocalPeriodPureGapWords.lean`: the actual old gap between two
  aligned sites in the source power has exact spelling (A^d), with
  (d) computed from the two physical positions. Adjoining sites
  of equal raw width and phase have equal aligned span.
- `LocalPeriodSingleSiteCommutation.lean`: for two ordered disjoint
  sites of equal aligned span, putting the common replacement at
  the left site only or at the right site only gives two actual
  accepted words in the same literal exterior. Their respective
  in-window factors are (Psi A^d) and (A^dPsi). This is the
  witness premise of the already checked commutation law.
- Still open: the two-sites-installed witness at the least distance,
  and the joint multi-site replay with short gaps used by the
  simultaneous-return code oracle. The subtype of aligned widths
  and the exact former-gap witnesses can be reused from here.
  This checkpoint is not the complete revised Lemma 5.3.
