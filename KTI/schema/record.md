# Record schema v1

Each JSON Lines entry contains `id`, `source` (a namespace for a work/edition
track), `edition` (Git commit or PDF SHA-256), `kind`, `heading`, `status`,
and `locator`. The locator is either `path,line,end_path,end_line,label?`
or `path,pdf_page,text_line,printed_label,sha256`. A printed label is not a
printed page. Only the publisher may confirm printed page numbering.

Optional independent fields: author/title/year/DOI/arXiv, printed and anthology
page ranges, proof span, statement (original paraphrase), assumptions,
quantifiers, conclusion, concepts/synonyms, normalised formula, links with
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
