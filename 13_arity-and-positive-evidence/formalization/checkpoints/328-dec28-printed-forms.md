# CP328 — Every numbered entry in the printed scope

- Manuscript: the edition of 28 December at `6478503d`. Crosswalk: [COVERAGE_DEC28.md](../COVERAGE_DEC28.md).
- Lean sources: `5fb7656b0a61b46779ee38942128d5efe94313bb` on the branch `13/lean-general`.

## Verification

[Run 52152273146](https://github.com/growupkuriyama-hub/Papers/actions/runs/52152273146) on that commit passed:
`lake build P13` with warnings as errors, all 321 regression files, and
2736 axiom queries. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The scan for `sorry`, `sorryAx` and `native_decide` passed.

## Entries that had a variant or a gap at checkpoint 327

- Lemma 2.4(a): the claim on good rules (`good_context`).
- Proposition 3.5: the printed sorts and annotated rules, with one template for
  each annotated rule.
- Corollary 3.12: the update time of the conservative learner (`update_time`).
- Lemma 4.2: a parse with fewest nodes and any nondeterministic automaton.
- Lemma 5.3: postorder visits, parts (a) to (c).
- Lemma 5.4: any two selections of disjoint subtrees with the same record.

`General.height_bound` and `General.dense`, used before, are removed.

## Remaining differences

They are in the notes of the crosswalk: constants in Section 5.2, and the
decision procedure for TC(s) in the text after Definition 2.5, which has no number.
The correspondence between prose and Lean was made by an AI and has not been
reviewed independently.
