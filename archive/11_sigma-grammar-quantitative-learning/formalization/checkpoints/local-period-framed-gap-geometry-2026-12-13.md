# Actual boundary markers for a group of framed sites

`LocalPeriodFringePlan.lean` constructs one true parse plan for
the entire ordered group. Its raw site subtrees have the common new
candidate, and each letter in the adjoining original fringe is
protected by a true identity leaf. The selection has an actual
left start and right end at the aligned boundaries of each site,
including sites with an empty left or right fringe. All selected
slots lie within those framed sites. A smoke check verifies both
boundaries in a literal four-letter parse containing two sites.

A separate literal identity identifies a stored layout gap
directly as a half-open slice of the old derived word. This enables
a proof about the *aligned* gap between the end and the start
markers, not the larger gap between the raw subtrees.

Next precise step: for two consecutive framed sites, show that
their right and left boundary slots are adjacent in the sorted
location list and identify the corresponding layout gap. Combine
its width formula and the proved short-gap bound with the joint
site/gap replay. For chains of (M+1) sites, apply simultaneous
returns to the resulting parallel list of old and short gaps.
The remaining common-context and final degree-30 claims are open.
