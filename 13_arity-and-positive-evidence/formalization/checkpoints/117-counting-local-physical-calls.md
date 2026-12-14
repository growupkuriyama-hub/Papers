# Checkpoint 117: callable building blocks for physical counting

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The physical raw edge oracle can feed an arbitrary binary-choice
  caller. Accepting continuation is equivalent in both directions,
  not merely a selected replay on a favorable choice stream.
- Protected caller registers now seed both raw ordinal layouts,
  regardless of previous scratch contents. A selected move calls
  the real edge algorithm and updates the current vertex to the
  candidate on a true bit; on a false bit it stutters, exactly as
  the existing indexed controller does. The selected countdown tick
  composes this with a physical subtraction and consumes exactly
  one unit of positive fuel.
- Generic bounded vertex guesses, exact re-entrant selection,
  heterogeneous fixed-control dispatch, and local refinement to
  indexed code are available inside Paper 13. The reused proof
  bodies and original blob IDs are recorded in the local provenance
  note; only their import paths changed. The old paper and the
  frozen vendor snapshot were not edited.
- The new regression replays numeric bank seeding and unchanged
  protected columns. The adapted vertex-selection regression
  covers legal, out-of-range and incorrectly continued choices.

Next: implement the four-site physical countdown loop (fuel guard,
strict vertex selection, selected tick, goal test). Prove both
arbitrary-choice soundness and witness completeness with the local
command-refinement interface. Then connect it to the ordinal
survey, counting rounds, final acceptance and blank/header
initialization. A selected tick is not yet a full physical walk
or a proof of standard-machine membership.

Verification: standalone build and 1,663 axiom inspections passed;
new seeding and vertex-selection executable replays passed.
Inherited regressions are unchanged; umbrella import was replayed.
No warnings or placeholders.
