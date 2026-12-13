# 52. Lemma 5.8 and the quantitative bound for a shortest slot

Only Paper 13's Lean formalization was changed.

- Lemma 3.3(c): extending an outside-ideal word to an exposed
  type, comparing with one fixed name in its commuting fibre,
  and using a common root yields a finite set of nonempty
  bases. A base is a prefix of that fixed name, so a canonical
  primitive-root algorithm is unnecessary.
- factor_of_power cuts the literal factor into two fringes
  totalling at most twice the base length and a whole power.
  The empty-interior case is covered. The existing regular
  expression for bounded shapes yields the outside-ideal cover.
- Grouping copies via the exact factorial exponent of the
  product semigroup makes each base idempotent for both
  morphisms. The leftover copies cost a fixed bounded fringe.
- The greedy safe-ideal cuts in Lemma 5.8 give unchanged
  fragments which are either short or outside the ideal.
  slot_decomposition bounds the actual list of power pieces
  and their fringe lengths; replace_slot_power checks the
  distribution and independent test of the positive residue
  at or below the least period (or the original exponent).
- Shortest-slot minimality forbids any decrease by a residue.
  Each original power therefore lies inside the period cutoff.
  local_power_in_slot applies Lemma 5.6 to its real source
  occurrence. shortest_slot_bound gives a uniform coefficient
  chosen before the grammar/slot and uses the actual number
  of distinct image sizes in the exponent.

Next: discharge both shortest-slot premises from a shortest
completion of the full pattern; connect the binary grammar
parse height to the existing annotated-height and epsilon-free
slot automaton theorems. Sum one-hole slots with literal
letters, then proceed to the current diagonal degree bound,
normal forms and remaining learning statements. The optional
explicit factorization-forest constant in 5.7 is still separate.
