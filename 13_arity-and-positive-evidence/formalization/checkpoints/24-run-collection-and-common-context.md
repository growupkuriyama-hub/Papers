# Checkpoint 24: realizing the gathered words in several runs

- An offset-aware clip gives a cell that spells the exact old substring
  before the move, and the retained fragments and one full copy
  afterwards (or no copy when the stretch had none).
- With unchanged pieces and inserted pieces between the donor cells,
  gathering realizes the clipped row by successive two-hole transfers.
  The positive gap starts with the three protected copies and grows
  through the material already processed. Length and word distribution
  are preserved. The fourth-power membership witness comes from the
  original completion. In a list of disjoint run sections these
  equivalences compose, and the last copy of each run is untouched.
- A shared literal/component template gives a common context after
  removing the enlarged heads. The three protected copies explicitly
  ensure positive gaps. When two framed stages have the checked head
  occurrences in the original completion, equal normalized records
  imply equal lengths of the original reset words. The stage
  certificates need only give membership before gathering; membership
  after gathering is proved, not assumed.
- The new regression separates two runs by a literal. It gathers two
  copies into one head and one into the other, checks both exact
  spellings, and confirms length conservation.

Still partial for Lemma 4.5. The missing link is to derive, for an
arbitrary actual reset selection, both a RunStage and its head
Occurrence. Use one ordered outer factorization of the original
completion: observer slots split into run/literal pieces, each
maximal unmarked subtree component is assigned to one piece, and
the fixed letters between component rows remain identical across
stages. Use actual offsets rather than an existential substring
match for the per-stretch donor indices. Then the budget from
checkpoint 23 certifies that the enlarged heads stay in their
original slots. Only after this link can the existing comparison
and counting close the paper's general lemma.

Standalone: 20 smoke files, 174 audited declarations, no sorryAx.
