# Record schema v1

Each JSON Lines entry contains `id`, `source` (a namespace for a work/edition
track), `edition` (Git commit or PDF SHA-256), `kind`, `heading`, `status`,
and `locator`. The locator is either `path,line,end_path,end_line,label?`
or `path,pdf_page,text_line,printed_label,sha256`. A printed label is not a
printed page. Printed page numbering needs independent confirmation.
For the block-layout PDF extractors (v2 and later), `text_line` counts Poppler lines in block order, not
`pdftotext -layout` rows. The optional `line_span` is 1 or 2 and `bbox` is
[xMin, yMin, xMax, yMax] in Poppler page coordinates. The extractor tag
tells consumers which location convention applies. Updating therefore
regenerates PDF candidate IDs while leaving public TeX IDs unchanged.

Optional independent fields: author/title/year/DOI/arXiv, printed and anthology
page ranges, proof span, statement (original paraphrase), assumptions,
quantifiers, conclusion, concepts/synonyms, curated formula spellings (`formulas`), links with
relation/evidence, math_status and Lean mapping. Missing means unknown, not
false. `candidate` means extracted location only. `source_checked_locator`
means a manually inspected passage; it does not mean independently proved.
`mapped_via_audited_coverage` points to a prior audit, not a new Lean build.

Labelled TeX IDs hash the source track and label and survive line moves.
Unlabelled TeX and machine PDF candidates use position-dependent IDs, and
cannot become durable literature identities until reconciled. SHA checks
validate bytes, not the correctness of a citation. The index keeps one active
edition per source track; give frozen/archive editions distinct source keys
until a full version graph is implemented.

A `formulas` list contains strings intended for retrieval. A spelling can
use standardized typography rather than reproduce the source verbatim.
Matches do not assert mathematical equivalence. `content_provenance`
distinguishes paraphrase and retrieval aliases from primary-source wording.
Annotations bind to the exact source track, Git commit and TeX label;
the generator refuses stale or duplicate annotations.

## Edges

The separate JSONL file stores one `explicit_tex_reference` edge per
directed pair of KTI IDs. The `from` and `to` endpoints belong to the same
`source` and `edition`; `from_label` may be null for unlabelled statements.
Each item of `evidence` gives the TeX `path`, `line` and `section` (either
`statement` or `adjacent_proof`). The edge asserts observable citation
syntax, not necessity, implication, equivalence, or Lean proof dependency.

A `lean` mapping can use `coverage`, `coverage_line`, and `audit_report`
against `verified_baseline`. For example, a Stage 9 mapping resolves to a
row of the audited crosswalk, not necessarily a single Lean declaration.
The statement number belongs to that audited edition. Locator status and
Lean verification provenance are independent.

A bilingual source track may add `parallel_locator` with the other
language's pinned TeX path, opening line and heading. The source
edition remains the same Git commit. Correspondence of numbered
environments is checked by kind, label and reconstructed counter
in the pinned entrypoint order; this is not a certification of
translation equivalence. The English locator remains the ID basis.

An audit mapping may additionally record `audited_source` (the audited
manuscript commit), `proof_commit`, `workflow_run`, named `witnesses`,
`scope`, `source_match` and `correspondence`. A different source
commit can be linked only after an exact active-source match is checked.
Such a match does not validate the mathematical correspondence; retain
limitations of the existing crosswalk explicitly.
