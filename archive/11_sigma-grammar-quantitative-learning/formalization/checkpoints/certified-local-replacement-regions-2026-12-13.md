# Independently replayable regions from a common actual derivation

This checkpoint removes the remaining dependence on a shared choice of cuts:
ordinary gap subtrees and explicitly named site subtrees may now come from
different frontiers of the same original derivation. If their spans tile that
derivation, the locations form a true antichain and their arbitrary combined
replacement is an actual parse. The exact old spelling and the short new
spelling are both certified for each chosen interval. The regression includes
a replacement that increases its source width before another changed region,
as well as a negative check that leaving the second region old is different.

Next: form aligned-site recipes from unchanged fringe regions and a specified
raw occurrence, alternate them with the independently prepared short gaps,
and connect contiguous site runs to the simultaneous-return identity.
The entire local-period bound and uniform exponent are not yet discharged.

Validation: full P11 build, 135 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
