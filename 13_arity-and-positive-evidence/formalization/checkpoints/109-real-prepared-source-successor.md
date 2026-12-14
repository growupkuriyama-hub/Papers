# Checkpoint 109: a real prepared source successor

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- One fixed binary-tape program starting from the two prepared
  banks reads the original input and work bit, selects the actual
  source instruction with the supplied choice, patches the bit
  using the already computed mask, and moves both recorded heads.
  The update does not recompute the work-bit observation.
- `prepared_live_successor` has the outcome of the original packed
  source step, including a rejected ordinal if either head exceeds
  its boundary. The mathematically meaningful columns are exact
  and the binary execution has one all-prefix space bound. Terminal
  commands park without running an update. The tests include both
  recorded-head failure routes, an intentionally incorrect terminal
  outcome, and a successful bit change driven by a literal input bit.
- Nondestructive numeric register equality and a two-head comparison
  now have exact return flags and tape-preservation proofs.
  Equality of active configuration ordinals is equivalent to four
  exact field equalities, so the edge adapter can compare decoded
  targets without repacking the successor merely for comparison.
- The transition's banks and initial source-control number are
  still prepared inputs. Decode and fill those banks from the
  supplied ordinal, link the target-field checks to the actual
  successor, and then run the physical virtual-edge and counting
  controllers. Neither blank-start successor nor end-to-end
  Proposition 9.1 is claimed here.

Verification: standalone build, 108 executable regression files, and
1,516 axiom inspections passed; no warnings or placeholders.
