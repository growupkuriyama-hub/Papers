# Checkpoint 231: connect the Stage-5 nested windows to shortest slots

The cut inside a shortest accepted slot comes with a positive-period
bound from the actual semantic minimum. The corresponding call in
`local_power_in_slot` now uses `Stage5.local_period_nested` directly.
This gives the same numeric bound and feeds it to the existing
one-hole shortest-completion proof. No premise about all smaller
windows is needed. The old proof is retained solely as a checked
alternative; the grammar, typing, measures, and statement are unchanged.
