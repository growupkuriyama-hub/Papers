#!/usr/bin/env python3
"""Route E: price of locality for differential object marking (zero-error, context = animacy of both NPs,
observed by speaker and listener). Confusable configurations: both arguments animate (reversible events).
Global policy: mark the object iff both animate. Object-local policy (marking may depend only on the object's
own features): must mark every animate object. Price of locality = P(subject inanimate, object animate).
Prints the two costs for a grid of illustrative distributions (NOT corpus estimates)."""
for p_sa in (0.9, 0.7, 0.5):          # P(subject animate)
    for p_oa in (0.1, 0.3, 0.5):      # P(object animate), independent here (illustrative)
        glob = p_sa*p_oa; loc = p_oa
        print(f"P(S anim)={p_sa:.1f} P(O anim)={p_oa:.1f}: global={glob:.3f} local(object-only)={loc:.3f} price={loc-glob:.3f}")
