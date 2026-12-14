# Checkpoint 97: effective regular labels and actual input observation

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- **Corollary 7.7.** The finite compiled DFA typing no longer needs
  choice for its finite image roster. Start with the letter
  transformations and close under their right actions; a shortest
  path has at most one visit to each state. This computes exactly the
  positive image, not the monoid image with an added empty word.
  Applying the concrete fixed-cap operator to this roster has the
  exact original reduced semantics and the fixed-profile work bound.
- **Lemma 5.7.** The sharper numerical estimate is connected to the
  standard ordered-interval height premise on `T × T` (not an
  enlarged identity extension). Every positive interval stays
  nonempty both before and after all replacements, and the pair
  values multiply when cut intervals are joined. No extra forest
  premise on the grammar is needed. The externally cited general
  forest height theorem itself remains an explicit premise.
- **Proposition 9.1.** Factor a packed source transition into one
  original-input observation and a local packed update. The result
  of the edge query uses the same observation for all choices.
  Seeking one input position moves the head one cell at a time and
  terminates within the original input's length plus one. Composing
  the sequential access with the indexed positive reduction preserves
  its exact reduction theorem. A fixed, compiled binary-work-tape
  command also reads the actual source bit or end marker from an
  already formatted address, returns the symbol in control, and
  preserves all other tape fields. Initializing the address and
  compiling all successor and counting register updates as physical
  binary-tape operations are separate remaining obligations.

Reuse: ten local sources in `P13/PhysicalInputRead/` are from Paper
11 at `6708787b9782bebefcc732a637892b41d2751224` (imports adjusted
only). The 211-file `P11/` snapshot is unchanged. No manuscript,
PDF, sibling source, or Paper 11 working directory was modified.

Verification: Lean 4.19 warning-as-error build, 92 smoke files,
1367 axiom queries, and all 211 snapshot byte hashes passed.
