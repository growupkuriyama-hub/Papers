# Checkpoint 263: final bilingual verification audit

## Mathematical result

The verification target is the exact bilingual manuscript at
`423ea732` (PDFs at `eb465df1`). The English and Japanese sources
both contain 59 numbered entries: 30 lemmas, 9 propositions, 7
corollaries, 6 theorems, 3 definitions and 4 examples. The 52
mathematical claims match the statement coverage; the definitions
and examples have separate mappings. Neither edition nor either
PDF was changed by this final formalization pass.

The last former dependency was the standard-model part of
Proposition 9.2. The proof merged at
`4bfad6bbea11f08596dfdfe1b7e032f880592e0a` (PR #751) proves
`P13.Diagnostics.ReachabilityDFA.proposition_9_2` with no
additional complexity premises. It proves both composition and
recognizer preimages on the same fixed binary model, by re-running
the upstream program at requested virtual input positions. The
previous relative form is not an assumption of the final result.
The transition-table time bound uses its stated operation model;
the `NL`-completeness result uses the fixed literal binary codec.

## Verification record

- **Fresh standalone build.** A new directory contained only an
  archive of Paper 13's formalization. The package's Lean output
  was rebuilt from source; the pinned standard package caches were
  reused. On that fresh build the final committed proof sources
  replaced exactly the changed files and the whole package built
  again. There is no source dependency on a sibling paper.
- **245 smoke files passed with warnings as errors.**
  [File-by-file inventory](263-final-smoke-roster.txt). The complete
  242-file regression run caught a type-checking problem in the
  concrete proof fixture `VirtualInputFeederSmoke.lean`: the
  fixture needed explicit arithmetic proofs for the zero head
  and the zero-slope bound. Only that fixture was repaired and
  rerun; the physical reader and its mathematical theorem did not
  change. Three newer files passed separately. The four optional
  native feeder cases passed separately and are not counted in 245.
- **2,571 named axiom checks**, matched name-for-name against
  `Audit.lean`: 2,559 in the full baseline sweep and 12 in
  the final extension. No `sorryAx` or unexpected axiom was
  reported. In particular, the final Proposition 9.2 lists
  only `propext`, `Classical.choice` and `Quot.sound`.
- **211 of 211 SHA-256 hashes matched** for the locally migrated
  immutable Lean sources. All repository changes are confined
  to `13_arity-and-positive-evidence/formalization/`.

To reproduce the package build and standard regressions use
`sh check.sh` with the pinned Lean and mathlib. The final audit
adds no new mathematical assumptions. A new manuscript revision
should be matched to this baseline before reusing these claims.
