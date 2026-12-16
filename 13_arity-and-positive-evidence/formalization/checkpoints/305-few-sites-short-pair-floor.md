# CP305 — actual short pair floor for Lemma 5.4

Stage 9 English source 88ce714, period.tex, Few sites. Previously the
checked comparison assumed a rank floor for every full display up to
the display budget. The current proof asks for the floor only on
nonempty aligned changes of cost at most 2F+H0.

- `display_image_of_pairs`: right multiplication takes the image to
  the set image under its action; a pair image is contained in the
  anchor image, so its cardinality floor implies set equality.
  Induction transports that exact image along any list of bridges.
- `shifted_sites_pair_floor`: for each consecutive selected pair,
  constructs the concatenation of the two changes and their genuinely
  shortened gap, bounding its full cost (including leading copies) by
  2F+H0. The whole display is used for crossing, never for the floor.
- `few_sites_pair_floor`: constructs actual nonempty aligned
  WindowChange witnesses before invoking the floor; type and length are
  transferred separately. The original wrappers are kept for existing
  proof clients.

Focused warning-as-error compilation and all three named axiom checks
passed (only propext, Classical.choice, Quot.sound). Next: thread the
short-pair floor through the local-period recurrence and reconcile the
full bilingual coverage map. Manuscript/PDF unchanged.
