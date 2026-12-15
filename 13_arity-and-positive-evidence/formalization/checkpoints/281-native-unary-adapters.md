# 281 — Actual unary MCFG adapters for the fixed-cap transform

The private adapters of the singleton-block transformation are now
implemented as actual native MCFG templates, not only as word identities.
Each one inserts one letter into one named component and copies every
other component. It is positive, ordered, linear nondeleting and
non-adjacent, has the same fan-out on both sides, and writes just one
terminal. Replay of a chain yields the requested prefix or suffix without
modifying any other component. Prefixing requires the reverse order
bottom-to-top; suffixing uses the original order.

Lean 4.19 warning-as-error, concrete two-component tests, and named
axiom audits passed with no sorryAx. Remaining: assemble the transformed
core templates and attach the private chains throughout actual grammar
derivations. This checkpoint does not yet prove the grammar-wide
correspondence or the whole fixed-cap result.
