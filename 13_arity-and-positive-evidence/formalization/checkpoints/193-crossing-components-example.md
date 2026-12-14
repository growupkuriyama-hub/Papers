# Checkpoint 193: the crossing-components example

Source `86e202a2`. No manuscript changes.

- The actual fan-out-two grammar in Example 3.7 is good and generates
  exactly the two independent positive counters with the crossing
  template and one separator.
- Support is an onto finite-semigroup typing. Its least ideal is the
  singleton full support; the two-letter idempotent is outside it,
  and the displayed two names do not commute.
- The same language satisfies the typed substitution condition at
  every arity. Internal sortedness and support determine the boundary
  comparisons, and the shared exterior cancels from the two
  balances and the separator count. The proof works for arbitrary
  other contexts without choosing new component boundaries.
- The exact positional window proof excludes even the deletion-only
  case of the CFL pumping conclusion. This formalizes the substantive
  contradiction in the example; the standard CFL pumping lemma
  itself is still used as an external fact to conclude non-CFL.

Regressions check the two independent counter cases and the checked
grammar and pumping conclusions.
