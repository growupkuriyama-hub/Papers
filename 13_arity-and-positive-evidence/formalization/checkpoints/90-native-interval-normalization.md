# Checkpoint 90: complete interval normalization and metered query kernels

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- Lemma 2.2 is fully instantiated on native counted grammars:
  positive linear ordered rule templates compile to positive good
  templates with literal evaluation commuting with interval
  projection. Both tree simulations hold. The exact finite roster
  charges each rule to one old rule and one cut mask.
- Successful-use trimming preserves the exact maximum of minimum
  nonterminal yield lengths. The shortest marked dependency spine
  gives the `g*(1+tau)` thickness estimate, hence the same trimmed
  grammar satisfies the two printed bounds.
- First missing runtime layer: dependent Cartesian enumeration is
  exact and metered. The actual rule-instance test spells the whole
  rows and scans substrings using measured letter-by-letter equality.
  Next: wire the two together with deduplication and chart entry
  comparison, then the ordinary and reduced hypothesis compilers.
- No manuscript, PDF, or vendor changes.
