# Cancellation cutoff: verified bounded-case argument

The checker in `P10/CappedSensitivity.lean` decides any input threshold
`k` on an arbitrary finite ranked algebra. This does not by itself decide
whether some threshold works. The following bounded-case argument avoids
explicit construction of a context-pumping operator. It is a mathematical
proof now formalized in `P10/SensitivityCutoff.lean`.

Use state `s=(b,X)` (base value and outputs of all nonempty switches), and
let `r=max(1, maximum signature arity)`, `N=|A|·2^|A|`. A state is good
when `b∉X`. Assume the number of holes in all sensitive configurations is
bounded by some `U`. For each good state `s` attained by a concrete
configuration with endpoints in the non-leaf values, let `M(s)` be the
maximum number of its holes (and define it to be zero for unattained or
non-good states). The maximum is attained: for an attained good state
filter `{0,...,U}` by existence of a configuration with that summary,
and take the maximum of the nonempty finite set. The sensitivity criterion
is precisely goodness independently of which configuration realizes it.

For a sensitive fork with parent state `s` and child states `s_i`, every
`s_i` is good (isolate switches to one child). Replace **every** child by
a maximizing configuration for its own state. The composed state stays
`s` by the exact fork equation, regardless of the new number or type of its
holes. Thus `M(s)≥Σ_i M(s_i)`. At a fork with at least two children with
nonzero original hole count, `M(s)>M(s_i)` for each child with a nonzero
original count. At a fork with exactly one such child, the non-strict
inequality suffices. These statements use explicit same-state replacements,
not just equality of the sets of all outputs; the latter would forget
whether a nonempty switch returns to the base.

Compress the values `M(s)` over all states, by counting distinct values
strictly below a given value. The result `ρ(s)<N` preserves strict and weak
inequalities (the same compression idea used for cost ranks). For any
sensitive configuration of state `s`, induct on its context and show
`holes≤r^ρ(s)`. A ground or hole contributes 0 or 1. A single positive
child uses weak monotonicity. With two or more positive children, every
positive child has rank at most `ρ(s)-1`; using at most `r` such children
gives the claimed bound. In the empty-carrier case there are no states and
no sensitive ground witness, so it can be handled directly.

Therefore in the bounded case **every** sensitive configuration has at
most `r^N` holes. The exact checker at threshold `r^N+1` distinguishes
bounded from unbounded. In the bounded case, finite search from threshold
1 through `r^N+1` computes the least positive cancellation bound (with
the stated convention when there are no positive-hole sensitive cases).
`P10.computeCancellationNumber_none` and `P10.computeCancellationNumber_some`
verify the two outcomes. `P10.computeCancellationNumber_eq_number` connects
the output to the pre-existing cancellation number.
