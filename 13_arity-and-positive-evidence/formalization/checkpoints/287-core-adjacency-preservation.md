# 287 — Non-adjacency survives the fixed-cap core rewrite

The actual native core rewrite preserves the entire list of consecutive
variable pairs, not just the pairs contributed by the same child. A
nonempty intervening literal run still separates its neighbors; an
empty run remains empty. Consequently every good source rule produces
a good core rule with unchanged fan-out and rank, in addition to the
positive linear nondeleting and singleton-block properties of 286.

Lean 4.19 warning-as-error, adjacent and separated two-variable examples,
and two named axiom audits passed with no sorryAx. Next: attach the private
chains according to each actual variable occurrence, lift the resulting
core with chains to grammar derivations in both directions, and connect
the resulting presentation to fixed-cap witnesses and time bounds.
