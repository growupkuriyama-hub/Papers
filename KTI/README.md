# KTI: Kuriyama Theorem Index

KTI is a theorem index for **formal language theory, grammatical inference,
grammar learning and finite algebra**. It makes the definitions, theorems,
lemmas and examples of the literature in these fields searchable together
with their exact source location (TeX file and line, or PDF page and
coordinates) and an explicit verification state, including whether a
statement has been checked against its source and whether it is linked to
an audited Lean 4 formalization.

To our knowledge, no comparable claim-level, verification-aware index exists
for these fields. The long-term aim is an open, shared infrastructure for the
community. KTI is developed and maintained by Takayuki Kuriyama as an
independent project.

## Scope

KTI targets a curated corpus of **172 cataloged works (1952–2026)** held in
the companion literature repository Research-Library, together with the
author's own manuscripts in this Papers repository. The cataloged literature
is organized into the following thematic collections:

| Collection | Works |
| --- | ---: |
| Foundations of grammatical inference: identification in the limit, query learning, characteristic sets, PAC and higher-arity learnability | 22 |
| Substitutability and distributional learning of context-free grammars from positive data | 18 |
| Multiple context-free grammars and mildly context-sensitive formalisms: foundations and learning | 36 |
| Residual structure, canonical context-free grammars and strong learning | 7 |
| Syntactic concept lattices and finite algebra | 9 |
| Grammar semantics, categories and factorization | 4 |
| Algebraic foundations of automata theory: finite semigroups and monoids, varieties | 12 |
| Tree automata | 1 |
| Control sets, pushdown automata and typing | 15 |
| Philosophy of language, poverty of the stimulus and language acquisition | 20 |
| Finite groups, zero-sum problems and factorization theory | 4 |
| Tree grammar learning, reversibility and quantitative evidence | 11 |
| Arity and positive evidence | 7 |
| Grammar descriptional complexity, synchronizing codes and uniform membership | 6 |

Counts are taken from the pinned Research-Library catalog (172 records).

### Previously reported coverage (2026-12-19)

| | |
| --- | ---: |
| Cataloged works processed (private index) | 172 / 172 |
| Works with numbered-claim candidates | 130 |
| Candidate claim locators | 8,960 |
| Pages observed | 13,460 |
| Scanned works awaiting OCR | 14 |
| Author manuscripts indexed publicly (historical) | 6 source tracks, ~200 locators |
| Statements linked to audited Lean verification (historical) | 37 |

The private totals above are historical reported totals, not independently
reconciled by the later bounded connector checks in PROGRESS.md. Those
checks report per-batch observations rather than a cumulative ledger.

As of 2026-12-29, committed public artifacts contain 713 locators across
18 pinned source tracks, with 510 explicit TeX edges and 139 records with
Lean mappings (edition-specific records, not distinct audited theorems).

Candidate locators are automatic extraction results (numbered definitions,
theorems, lemmas, examples) and are reviewed progressively; they are not
checked statements. Works without numbered claims, such as books in the
philosophy of language, are indexed at the work level only. See
[PROGRESS.md](PROGRESS.md) and [ROADMAP.md](ROADMAP.md).

## Components

- **Search index** (`kti.py`): SQLite FTS5 search over statements,
  hypotheses, conclusions and curated formula spellings, with source and
  edition filters.
- **Source locators**: every record is pinned to a source edition and a
  TeX path/line or PDF page/coordinates. A locator is never inferred from a
  file name.
- **Verification states**: extraction candidates, source-inspected
  statements and audited proofs are kept distinct. Links to Lean 4
  verification are recorded explicitly and never transferred between
  editions.
- **Reference links** (`links.py`) and **edition comparison**
  (`editions.py`): explicit cross-references inside indexed statements, and
  label-level comparison of two pinned editions.
- **Lean integration**: audited Lean declarations are linked from records;
  reusable verified mathematics lives in
  [KuriyamaMathlib](../kuriyamaMathlib/README.md).

## What is public

Third-party literature is processed only from an authorized private copy.
The public repository contains **no** third-party PDFs, extracted text,
databases or private catalog data; for the literature corpus only aggregate
counts and the tools are published. Public record files currently cover the
author's own manuscripts, including distinct pinned editions of Paper 13.
The current public artifact counts are above.

## Related projects

- [KuriyamaMathlib](../kuriyamaMathlib/README.md): a standalone Lean 4 library
  for formal languages and grammatical inference.
- Research-Library (private): the primary-source literature repository.
  PDFs are the source of truth; KTI identifies and locates claims in them.

Read [AGENTS.md](AGENTS.md) for the shortest workflow and
[PROGRESS.md](PROGRESS.md) for the distinction between candidates, checked
statements and audited proofs.

## Public search

Python 3.10+ with SQLite FTS5. From the Papers root:

```sh
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-01-13.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-02v5-09-11-12.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-13-bplus.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-13-stage9.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite search 'minimum image size' --field conclusion
python3 KTI/kti.py --db /tmp/kti.sqlite search 'uniform permutation semantic correctness' --source paper-09 --any
python3 KTI/kti.py --db /tmp/kti.sqlite search '2ⁿ' --source paper-09 --formula
python3 KTI/benchmarks/retrieval-pilot.py
python3 KTI/kti.py --db /tmp/kti.sqlite get KTI-...
python3 -m unittest discover -s KTI/tests -v
```

To regenerate raw TeX locators from a clean snapshot (use a source key
including a version tag for a frozen edition that must coexist):

```sh
python3 KTI/kti.py --db /tmp/kti-tex.sqlite tex . 01_fixed-h-cfg/main.tex paper-01 "$(git rev-parse HEAD)"
```

The TeX ingestion revision is supplied by the caller. Use the linked revision
to resolve file and line; a locator is not a page number. Search emits compact
JSON; detailed summaries and hypotheses require `get`. The `search(db, ...)`
Python API returns full records. Ranking is lexical BM25, not a judgment of
whether the assumptions of a theorem are met. The default requires every
query token; `--any` broadens the query and can admit noise. `--formula`
searches curated formula spellings, with exact lookup after a limited TeX
and Unicode normalization. It does not expand author macros, apply algebraic
identities, or search unannotated formulas. Reimport the public JSONL files
in existing databases to populate new formula rows. Version-1 databases
are automatically migrated to version 2 on first open: the text index is
rebuilt from the stored locator records to repair string-valued hypotheses.
No original PDF or TeX file is needed for that migration.

## Find what a result cites

`paper-13-bplus` is the December 15 B+ revision. `paper-13` remains the
earlier pinned TeX edition; the two coexist and are not interchangeable.
For an exact TeX label, always scope a query to the desired source.

```sh
python3 KTI/links.py neighbors KTI/records/tex-links.jsonl prop:degree --source paper-13-bplus
python3 KTI/links.py neighbors KTI/records/tex-links.jsonl lem:fewsites --source paper-13-bplus --incoming
python3 KTI/links.py build . KTI/records/papers-*.jsonl
```

Edges identify explicit TeX references inside an indexed statement or an
immediately following same-file proof. Each has a pinned revision plus
path, line and scope. The raw graph is not a logical dependency graph:
appendix proofs written elsewhere, implicit references, bibliography
citations, and targets outside the index are not linked. A full or
sufficiently deep Git checkout is needed to regenerate pinned data.

## Compare two pinned editions

```sh
python3 KTI/editions.py . paper-13 paper-13-bplus KTI/records/papers-*.jsonl
```

This pairs exact TeX labels and compares literal statement and adjacent
proof-body bytes separately. It does not resolve macros, compare the
meaning of definitions elsewhere, infer renamed labels or transfer
formal verification. See the [Paper 13 comparison](records/edition-13-bplus.json).

## Private corpus

Only process a locally authorized checkout or authorized copies. A batch
ingestion requires PyYAML, Poppler and a pinned Research-Library catalog:

```sh
umask 077
python3 KTI/kti.py --private --db /path/to/private/kti.sqlite catalog \
  /path/to/Research-Library /path/to/Research-Library/catalog.yaml --id REF-... --limit 5
```

Do not place the database, PDFs, extraction output, or catalog in the public
repository. PDF ingestion requires the private flag and verifies a SHA-256
before calling Poppler. It stores the candidate heading label and page/line
locator, **not** the full raw text. Failed entries are emitted as not
processed. Hash-identical inputs are skipped; unexpected hashes never silently
replace results. A PDF page number is 1-based and is not inferred to be the
printed or anthology page. Access to the private PDFs still requires the
source repository permissions.

Candidate extraction uses Poppler's per-block lines so that a heading in a
right-hand column does not depend on what appears on the same row to its left.
It also recognizes a kind and number split across two neighboring lines within
a block. A locator contains PDF coordinates; the bounding box covers the
extracted line(s), not the complete theorem. Raw control glyphs that are invalid
XML are replaced in memory, with replacement counts reported. Candidates can
include line-initial citations and can miss OCR scans and unnumbered claims.
No candidate is promoted by extraction. See [schema/record.md](schema/record.md).
Run the rendered-page check on public Git objects with
`python3 KTI/benchmarks/pdf-heading-gold.py .`.

Regenerate the additional public snapshot directly from its pinned Git tree:

```sh
python3 KTI/public_snapshot.py . 02294160899a05c2096d2d9817d0bc6a46da8370 \
  paper-02-v5 paper-09 paper-11 paper-12 \
  --annotations KTI/records/annotations-02v5-09-11-12.json
```

## Paper 13 Stage 9 verification links

`paper-13-stage9` locates the 44 numbered entries in the frozen Stage 9
English TeX edition. Its 37 mathematical statements link to the exact
row of the prior bilingual Lean verification crosswalk. Three definitions
and four examples are indexed without theorem-level verification tags.
`edition` pins the source; `lean.verified_baseline` separately pins the
audit. These pointers do not imply a new KTI proof check or transfer the
audit to `paper-13-bplus` or another edition.

```sh
python3 KTI/stage9_snapshot.py . > /tmp/kti-stage9.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite search 'Few sites' --source paper-13-stage9
```

## Held-out PDF check

The fixture compares printed headings with extraction on two native-text
pages and two scanned pages. It reports text-layer coverage separately
from heading hits and extras. Save the public PDFs from
[Yoshinaka 2015](https://aclanthology.org/W15-2308.pdf) as `yosh.pdf`
and the [UIC scan of Gold 1967](https://homepages.math.uic.edu/~lreyzin/papers/gold67.pdf)
as `gold.pdf` in the same folder. The benchmark verifies the hashes before
extracting; it does not download or commit either PDF.

```sh
python3 KTI/benchmarks/pdf-heldout.py /path/to/public-pdfs
```

## Find a Paper 13 result by exact number

The `paper-13-dec17-revision` source pins the December 17 editorial
revision as present on main at `da62802`. It has 40 numbered entries and
two unnumbered definitions. Printed numbers are tied to the numbering
table at that revision. They do not confer Lean verification: the 37
Lean audit pointers for the older edition stay on `paper-13-stage9`.

```sh
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-13-dec17-revision.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite locate 4.3 --source paper-13-dec17-revision
python3 KTI/kti.py --db /tmp/kti.sqlite locate lem:savings --source paper-13-dec17-revision
python3 KTI/paper13_revision.py . > /tmp/paper13-revision.jsonl
python3 KTI/links.py neighbors KTI/records/tex-links-13-dec17-revision.jsonl th:main --source paper-13-dec17-revision
```

`locate` returns exact matches, never an inferred alias. If the edition
has no indexed printed number, use the TeX label. Results on different
editions can denote different claims even when the number is identical.

To reproduce the small text-lookup comparison with and without the six
source-inspected summaries, run:

```sh
python3 KTI/benchmarks/editorial-retrieval.py
```

This measures ranked lookup for eight fixed questions in the pinned
editorial edition only; it is not a claim of general search accuracy.

To count what is searchable in an authorized private SQLite database
without printing source identifiers, run:

```sh
python3 KTI/kti.py --private --db /path/to/private/kti.sqlite pdf-counts
```

The report separates distinct PDF byte hashes from source keys. Page and
locator counts are observations per key, so aliases can repeat those
counts. This is an inventory of the supplied database, not a cumulative
ingestion ledger or an estimate of catalog coverage.

## Find a result on the December 19 audited edition

`paper-13-dec19-audited` pins the CP320 manuscript, not the moving
`main` branch. Its 34 mathematical statements point to the separately
pinned audit and numbered crosswalk. Definitions and examples are
locators without these mathematical-statement audit tags. Older tracks
are unchanged, and later manuscript revisions do not inherit these tags.

```sh
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-13-dec19-audited.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite locate 4.3 --source paper-13-dec19-audited
python3 KTI/paper13_dec19.py . > /tmp/paper13-dec19.jsonl
```

The later `paper-13-formal-exposition` track pins the renumbered
manuscript at `f5132d1`. For example, Evidence is **2.9** there, but
**2.6** on the CP320 track. The later track intentionally carries no
Lean verification metadata.

```sh
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-13-formal-exposition.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite locate 2.9 --source paper-13-formal-exposition
python3 KTI/paper13_exposition.py . > /tmp/paper13-exposition.jsonl
```

The separate `paper-13-dec20` track pins `f7d1185`, not moving main.
Geometry and short witnesses remains Lemma **2.5**, but the revised
part (a) now gives indexed subwords and the induced context. Its
source anchor is [English line 499](https://github.com/growupkuriyama-hub/Papers/blob/f7d1185a25fe385b48985886f8297d67ae730e00/13_arity-and-positive-evidence/classification.tex#L499)
([Japanese line 227](https://github.com/growupkuriyama-hub/Papers/blob/f7d1185a25fe385b48985886f8297d67ae730e00/13_arity-and-positive-evidence/japanese/classification.tex#L227)).
Neither exposition track inherits the CP320 audit.

```sh
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-13-dec20.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite locate 2.5 --source paper-13-dec20
python3 KTI/paper13_exposition.py . --source paper-13-dec20
```

## Japanese lookup on the December 23 Paper 13 edition

`paper-13-dec23` pins `bac43d4` (PDF refresh `11a34c8`).
The two authored entrypoints have matching 48 environments, 47 numbered;
the index includes corresponding Japanese line anchors and headings.
Four records have bilingual source-inspected summaries; the others are
locator candidates. This edition does not inherit the CP320 audit.
The DFA test, for example, is 7.8 rather than 2.15 in the December 20 track.

```sh
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-13-dec23.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite search '意味的固定列では文法自体も固定される？' --source paper-13-dec23 --ja
python3 KTI/kti.py --db /tmp/kti.sqlite get <ID>
python3 KTI/paper13_dec23.py . > /tmp/paper13-dec23.jsonl
```

The opt-in `--ja` lane requires an explicit source and ranks shared
adjacent Japanese-script character pairs in curated fields. It is
not a tokenizer for word meanings or a theorem applicability checker.
Inspect the original source before using the result. The [development
pilot](benchmarks/bilingual-retrieval-results.json) improves eight
targeted queries from 0/8 to 8/8 top-five correct label-and-edition
hits (7/8 at rank one). These are not independent held-out judgments.
The older #903 benchmark has its own hashed corpus manifest.

### CP325 manuscript-specific audit lookup

The source key `paper-13-cp325` refers only to manuscript `074a65a20be39792331b0e48a62ecedca1c60852`.
Regenerate its records with `python3 KTI/paper13_cp325.py .` in a checkout
containing the manuscript and audit commits. Use the coverage scope
and the [CP325 checkpoint](https://github.com/growupkuriyama-hub/Papers/blob/ea24968e06c83a609c28c2a34543ed1598b3eb4d/13_arity-and-positive-evidence/formalization/checkpoints/325-semantic-lock.md)
for the distinction between existing Lean verification and source matching.
The general semantic locking existence theorem is documented there as a
prose passage, not a numbered locator. Newer editorial tracks are separate.

### CP328 and CP331-era source lookup

Use `paper-13-cp328` for the 41-entry audited source `6478503d`,
and `paper-13-dec29` for the separate 40-entry source `0c49f5b7`
whose TeX matched main on 29 December. Regenerate using
`python3 KTI/paper13_cp328.py .` and
`python3 KTI/paper13_dec29.py .`, respectively. The latter's KTI
locators are not yet individually linked to the compound CP331 crosswalk,
even though its proof commit passed CI; consult
[CP331](https://github.com/growupkuriyama-hub/Papers/blob/812e5469772b378ad6bcfeabdb029c3ef0720317/13_arity-and-positive-evidence/formalization/checkpoints/331-mix.md).
Do not transfer CP328 mappings to the revised numbering or scope.
