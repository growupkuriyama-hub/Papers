# Checkpoint 224: the Stage-5 single nested-window proof

The revised English and Japanese sources in PR #707 use one
nested chain in Lemma 5.6, rather than a bound that quantifies
over every smaller window. The statement and exponent are unchanged.

`single_nested_step` chooses a real group of sites in the last third
of the current window. The numerical contradiction already rules
out an empty group. It selects one site and proves the inner copy
window is inside the actual node and the outer window. The only
inner input to the subsequent comparison is the change in that
one selected window. The site replay, literal gap cover and length
budget are connected to the earlier checked crossing argument.
If all outer changes had image size at least this inner change,
the site count would contradict the exchange bound.

`local_period_nested` recurses at the selected inner window only.
Both minima are attained. In the upward order, the outer minimum is
strictly smaller than the inner minimum because equality is excluded
by the replay lemma. There cannot be (ell) strict steps among
the (ell) possible image sizes. `local_period_nested_cutoff` uses
`R=min(nu,rho_L(A))` and verifies the same explicit threshold as
the legacy proof. No theorem about every smaller window is an
assumption of this route. It does not edit the manuscript.
