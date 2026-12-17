# Paper 11 archive

**TCS / I&C split:** [exact bilingual pre-split snapshot, omissions and restore instructions](pre-tcs-split-2026-12-07-6ecd224/).

Snapshot recorded 2026-12-06 17:25 UTC (2026-12-07 02:25 JST), from main commit `597e3f9a97987bc53d165aa4798d8dda08284456`. The 26-page edition and every tracked root file are stored unchanged in [pre-minimal-2026-12-07-597e3f9](pre-minimal-2026-12-07-597e3f9/). All research and review records remain in their original paths.

| File | Original Git blob checksum |
| --- | --- |
| `.gitignore` | `d8d04e59a259720a89f025d6aca317a08766e1da` |
| `PAPER.yaml` | `598f8616f6c7a79b701753df6de1da1f29b6d009` |
| `PROGRESS.md` | `3b931d5b83cd07334bf47805760cffc86991a1be` |
| `README.md` | `881bee8f7225fa9d7a0434b845496d78a084d96c` |
| `RESEARCH_PLAN.md` | `d8b836ac694687ab1116a23748079aacbbf87666` |
| `main.pdf` | `ff5d955f387850cbcc074172d6d36ec103ef735b` |
| `main.tex` | `a1ec2548cd1dfe5061efe4e596064d1b398205c8` |

SHA-256 (raw file bytes): `main.tex` = `8088c7bfcff3025665fd82f12e2dacae607ebed5ab0288d8628655b0ecaee3be`; `main.pdf` = `b07a485a7e927401f3c2e3d041490102af6d4ce5e4f131bff81974e7cabf8bae`.

## Recompile or restore without rolling back main

From the Paper 11 directory, in a clean working tree:

```sh
snapshot=archive/pre-minimal-2026-12-07-597e3f9
backup=$(mktemp -d)
cp -p main.tex main.pdf "$backup/"
work=$(mktemp -d)
cp -p "$snapshot"/main.tex "$snapshot"/main.pdf "$work/"
git hash-object "$work"/main.tex "$work"/main.pdf
(cd "$work" && latexmk -g -pdf -interaction=nonstopmode -halt-on-error main.tex)
```

The checksums before rebuilding must match the table. The source contains the bibliography inline and has no local TeX inputs, assets or styles; it uses standard TeX Live packages `article`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `enumitem`, `hyperref` and `microtype`. Rebuild metadata can change the PDF checksum. To restore the exact baseline, first keep the backup above, then use a new branch and copy **both** original files from the snapshot (not the rebuilt output), check with `git hash-object`, inspect the diff, and commit normally. Do not reset or force-push. Baseline blobs compared against local byte-for-byte copies, including a workspace-only restoration of the TeX.

The minimal-edition audit also rebuilt the archived TeX in a separate writable build directory with the available TeX Live format and verified the result was 26 pages. It did not overwrite the archived PDF.

- [TCS candidate at f72637a](tcs-candidate-2026-12-07-f72637a/): byte-exact English and Japanese sources and PDFs, before the I&C research branch.
