# Status: repeated-seed sentinels

Base main: 45c9851c8a950a55266b3af88a7f5bd8da4b07d6 (PR #281). This round targets the nongroup minimum obstruction left in that report. Manuscript and Lean unchanged.

## Checkpoint 1

- DRAFT: mark the first and last seed of each label. Any remaining subtree has two same-label anchors for each seed label inside it. Replacing the two anchors with the same bottom word fixes the row and column while an internal short yield is exchanged.
- DRAFT: take the gcd of all relevant equal-seed distances so the two long pure gaps can commute past anchors. A local shortest seed distance supplies a polynomial numerical bound and the collapse identity.
- Next: write full sentinel arithmetic and guard selection, check period and witness construction; then use the rectangular-group coordinate to generalize beyond bands.
