# Verification checkpoint, unchecked drafts

Based on main a4bc8195, against manuscript b0f324b9. None of these draft
files is a Lake module or a claimed proof. The known checked results remain
on main through checkpoint 234.

- Proposition92Core wraps the fixed binary recognizer and the actual
  deterministic total DFA-emptiness transducer into statement-level
  contracts. It should not claim an independent reproof of standard
  DFA-emptiness completeness or complement closure.
- ReachabilityGraphStreamStep packages the already checked emission and
  silent return using a controller-size-parametric lemma and a
  generic right-branch identity. It avoids the former simp invocation
  on the two nested physical control sums. This draft has not yet
  checked the concrete composition.
- For the next step, after a clean focused build, use the actual
  one-bit contract to iterate each ordinal interval. Avoid a per-ordinal
  numerical cost audit if exact deterministic acceptance and the all-prefix
  bound already hold: `deterministic_short_output` plus
  `finite_configuration_polynomial` preserve the exact word and bound the
  whole program. Blank initialization and final footer still need linking.

The local build cache can disappear between wakes. Rebuild the focused
module `P13.PhysicalCounting.ReachabilityGraphStreamGuard` first if needed.
Do not start two Lake builds writing the same .olean files.
