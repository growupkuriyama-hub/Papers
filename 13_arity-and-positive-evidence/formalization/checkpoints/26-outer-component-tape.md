# Checkpoint 26: the actual outer derivation tape

- Compile a TreeFrame into rows of letters and component indices. At
  each parent, replace only the selected child by its tape; the
  siblings use their actual fixed yields. Spelling with any tree at
  the frame's hole recovers that tree's full plugged yield.
- Each component index occurs exactly once across all output rows.
  The proof follows the linear nondeleting production template;
  it uses neither contiguous blocks of siblings nor distinct
  nonterminal names for occurrences.
- At the fan-out-one start, convert that same tape to paired spans.
  Original and revised words have the same span ordering and each
  component has a checked half-open interval in each word. These
  offsets are in the whole word, not merely inside a reset component.
- Regression: the chosen left child's components interleave with the
  right child's components, even though both have the same symbol.
  The original word `aab#ccd` changes to `xb#yd`; only the two chosen
  components become holes and all three exterior letters stay fixed.

Next for Lemma 4.5: split this tape at the original marked-run and
tested-slot boundaries. Absence of marks in a component guarantees
that a split visits only exterior letters, never divides a component.
Subtract its run's absolute start to obtain the input to checkpoint 25.
Use the resulting original slot-wise pieces to construct the enlarged
head recipes, and feed the repeated shared layout into checkpoint 24.
The global marking/cover bound and Theorem 2.4 are still incomplete.

Standalone: 22 smoke files, 184 axiom audits, no sorryAx.
