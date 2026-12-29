# Stage 0–1 checkpoint, 2026-12-15

- GitHub confirms Papers **public**; Research-Library **private**. Private
  catalog inspected at blob `1c0f597c8edf77fef2a2797af50d68ee0c681301`:
  172 entries, 12,234 summed individual-PDF pages, 172 distinct declared
  hashes. These are catalog counts, not a measured unique-works denominator.
  The brief's 19 volumes, 13,893 pages and 205 anthology entries are a
  different scope. Project-source identity, near-duplicates and cross-edition
  overlap are **not** reconciled; none is inferred from filenames alone.
- Papers snapshot `af3755c730fe9784b9b8b052a307aa78d6dda9ca`: Paper 01,
  42 TeX records in 1 file; Paper 13, 59 in 11 files. English entrypoints;
  101 total locators, including 3 source-inspected structured records and
  2 mappings to previously audited Lean declarations. No new mathematical
  proof or formula audits and no verified dependency edges in this run.
- Private pilot: 1 PDF, 21 pages, checksum matched catalog; 27 numbered
  candidate locations, no blank text-extraction pages. No restricted
  text, PDF bytes, source catalog, or database committed.
- Validation: 5 regression tests. [Pilot benchmark](benchmarks/first-pass.json)
  is a smoke baseline, not a claim of general recall or performance.
- Unfinished: remaining catalog PDFs and project-only sources, aliases and
  other editions, complete locator/content audit, semantic/formula search,
  dependency graph, bulk Lean maps, and any MCP deployment. No completion
  percentage assigned.

## 2026-12-15: public snapshot and PDF block-location pilot

- Public English manuscripts pinned at `02294160899a05c2096d2d9817d0bc6a46da8370`:
  Paper 02-v5 (36), 09 (25), 11 (22), 12 (15) add **98 locator candidates**.
  Together with 01 and 13: **199 public records** across six source tracks.
  The four new sets have no reviewed statements or Lean mappings yet.
- Private pilot: 30 catalog paths attempted, 14 exact PDFs retrieved and passed
  SHA-256 verification, 189 PDF pages, 229 location candidates, no blank
  extraction pages. For the other 16, this connector returned Not Found;
  that is not evidence that the catalog entries are missing or inaccessible
  through an authorized checkout. The new batch includes the initial pilot.
- On these 14 PDFs, the old line parser returned 214 candidates. Comparing
  distinct (document, PDF page, kind, printed label) keys, all 208 old keys
  were retained. Inspection of the 15 added keys found 14 numbered headings
  and one line-initial citation. This is an audit of additions only, not an
  estimate of overall precision or recall. No real split heading was found
  in this batch; that behavior is covered by a synthetic fixture.
- Seven PDFs caused invalid XML control glyphs; replacing the glyphs let all
  14 parse. Seven regression tests passed, including block boundaries, short
  split headings, catalog selection and the public/private API boundary.
  No private PDF, catalog, index, or extracted passages are committed.
- Next: ingest another bounded authorized batch; build a labelled PDF recall
  benchmark with a denominator, then expand checked statements and search.

## 2026-12-15: checked statements and formula lookup

- Nine locators (three each from Papers 09, 11 and 12) gained source-inspected
  assumptions and conclusions, search terms and formula spellings where useful.
  There are now **12 inspected records among 199 public locators**, not 12 new
  proof audits. No new Lean mappings. Annotations bind to pinned TeX labels
  and regenerate the committed snapshot byte for byte.
- Added source filters, optional any-token text matching and exact lookup of
  curated formula spellings with limited TeX/Unicode normalization.
- [Small judged pilot](benchmarks/retrieval-pilot.py): scoped lexical top-5
  changed from 6/9 (all tokens) to 9/9 (any token), with ranks 8/9 at top 1
  for the latter. Formula lookup matched the full expected set in 7/7 cases
  (4 positive, 3 negative). Queries and annotations were made in the same
  session; this is not an independent or corpus-wide benchmark.

## 2026-12-15: visually labelled PDF-page check

- Labelled every heading starting on eight rendered pages of four pinned,
  public author PDFs, including two pages without headings. Numbering is
  from the rendered PDFs, not inferred from TeX or generated candidates.
- Block extractor v2 found 9 of 11 headings and raised two false positives.
  Both misses were introductory letter labels. v3 detects a single
  uppercase label only with a heading delimiter. It finds 11/11 and still
  raises two false positives: one figure label referring to a theorem and one
  line-initial prose reference. The sample is tiny and reused for the fix.
- Reprocessed the same private PDFs with v3: 14 documents, 189 pages and
  230 candidates. Only aggregate counts are public. The working private
  database is local, not a durable remote mirror. Access to the other 16
  attempted paths remains unverified.
- Nine tests pass. Next: evaluate on a separate corpus before changing
  citation heuristics; continue bounded PDF ingestion and annotation.

## 2026-12-15: B+ source refresh and explicit reference graph

- The Paper 13 B+ manuscript at `00dc5048169979de56e85eab40c76318d431280d`
  adds 44 English TeX locators, including three source-inspected statements.
  The previous `paper-13` track remains pinned and searchable. No Lean
  coverage or earlier proof audit is imputed to the new editorial edition.
  Public totals: 243 records across seven source tracks (six paper
  families); 15 source-inspected records.
- 168 directed explicit references with 199 path/line observations across
  243 validated statement spans and 178 adjacent proof spans. There are
  33 occurrences targeting labels outside the indexed claims, not assumed
  missing TeX labels. These links are neither necessary proof dependencies
  nor a complete enumeration of cross-references.
- A disjoint private batch attempted 14 further catalog paths; nine
  checksum-matched PDFs yielded 180 pages and 159 candidates, with no empty
  extraction pages. Five connector lookups returned Not Found. Across the
  two disjoint pilots, 23 distinct PDF hashes and 369 pages have been
  processed, yielding 389 candidates with extractor v3. No private source,
  record list or working database was committed.
- Next: verify cross-edition mappings by statement rather than by label,
  keep extending the restricted pilot, and separately certify any claimed
  reuse of Lean results.

## 2026-12-15: Paper 13 edition comparison

- Comparing the two pinned Paper 13 tracks by exact label gives 41 paired
  labels: 39 byte-identical statement spans, two different. There are
  16 labels in the old index only and one in the new index only. Two
  unlabelled records per edition are outside this comparison.
- The two changed statement spans are `lem:decomp` (the former reference
  to the width lemma is replaced with explicit hypotheses) and
  `th:boolean` (theorem environment becomes corollary; its body is
  unchanged). This is a source comparison, not a proof of equivalence.
- The paired adjacent proof bodies are byte-identical for 27 labels and
  differ for five; nine could not be compared. In particular
  `prop:degree` has an identical statement but a changed proof body.
  Exact bytes never certify surrounding definitions, numbering, or the
  applicability of a prior Lean audit.
- 18 regression tests passed, and the report regenerates byte for byte.

## 2026-12-16: Stage 9 restart and audited-edition links

- Added the frozen Paper 13 Stage 9 English TeX track (`88ce714`) without
  replacing either prior edition. Public inventory: 287 records across
  eight edition tracks. The 44 new locations include 37 mathematical
  statements, three definitions and four examples.
- Linked the 37 statements, by exact label and verified source bytes, to
  their rows in the existing bilingual audit at `dba25f0` (CP311).
  These are mappings to recorded Lean verification, not new proofs or a
  new Lean run. The definitions and examples do not get theorem tags.
- Added 30 Stage 9 explicit TeX edges, increasing the public total to 198.
  Regenerated the new snapshot byte for byte; all 20 tests passed and the
  SQLite query for Few sites returned the Stage 9 locator.
- No new private ingestion in this batch. Next: extend the private corpus
  in a bounded checksum-verified batch, then benchmark retrieval on
  independently labelled queries. Keep the private data local.

## 2026-12-17: bounded PDF intake and scan triage

- Six connector responses matched the SHA-256 values of the pinned catalog.
  Local extraction processed 72 PDF pages and produced 33 numbered-location
  candidates, not verified statements. Three documents produced candidates.
  Two PDFs had extractable text but no matching headings. The remaining
  PDF had no extractable text on any of its five pages; Poppler found
  images on all five. Treat these as unsearched pages, not pages with no
  theorems. No OCR was attempted.
- These are per-batch counts, not a revised cumulative distinct total:
  earlier private batch manifests were unavailable for cross-run deduplication.
  Catalog-to-project provenance was not inferred. No restricted files,
  per-document metadata, or extracted text accompany this update.
- All 20 KTI tests passed. Next: visually label a held-out public PDF
  sample, including at least one page with image-only content, and report
  text-extraction coverage separately from numbered-heading recall. For
  further private intake, maintain a restricted hash ledger if a persistent
  authorized location is available.

## 2026-12-18: held-out extraction check on native and scanned PDFs

- Visually labelled four PDF pages, independently of the candidate output:
  Yoshinaka (2015), PDF 6–7 (printed 92–93), and Gold (1967), PDF
  23–24 (printed 469–470). The pinned hashes, public URLs, page numbers
  and heading IDs are in [the fixture](benchmarks/pdf-heldout.json); no PDF
  bytes or article prose are committed. Proof headings, prose references,
  section titles and equation numbers are excluded. Yoshinaka's Assumption 4
  is outside the configured heading-kind vocabulary.
- With unchanged Poppler extractor v3, Yoshinaka had text on both pages
  and matched 11/11 headings without extra candidates. Gold had no
  extractable text on either page and missed all three headings. The overall
  11/14 is a four-page check, not a corpus-wide recall estimate. Zero extra
  candidates on unsearched pages is not evidence of accuracy.
- [Reproduction](README.md#held-out-pdf-check) and
  [per-page results](benchmarks/pdf-heldout-results.json) are available.
  All 20 regression tests passed. Next: measure scan OCR separately using
  these same Gold pages, then evaluate on a new scan before changing the
  production parser. Preserve the original document's hash and page
  numbers in any derived locator.

## 2026-12-18: private intake and exact-label OCR pilot

- Three PDFs from a bounded private connector batch matched their catalog
  hashes. Local extraction processed 60 pages with no textless pages
  and returned 35 numbered-location candidates, not verified statements.
  The three hashes are distinct within this batch only. Closed and
  reopened the private database, replayed the same inputs without
  invoking extraction, and confirmed the row count remained 35.
  This tests same-run persistence, not cross-run availability or deduplication.
  No private identifiers, content, or database are committed.
- On the same two publicly available Gold scan pages, Poppler 26.05.0
  rasterization at 300 dpi followed by Tesseract 5.5.0 (English) and
  strict label matching recovered 1/3 headings, versus 0/3 without OCR.
  Page segmentation modes 3, 6 and 11 each recovered only Theorem I.6,
  with no extra candidates. I.7 and I.8 remain misses. This is a pilot,
  not a second independent sample or evidence of broad scan recall.
- Reproduce: `python3 KTI/benchmarks/pdf-ocr-pilot.py /path/to/gold.pdf`.
  The original PDF is hash-checked, and no OCR prose is persisted.
  The production extractor was not changed. All 20 regression tests passed.
  Next: label a different scan before testing improved recognition;
  separately verify whether an authorized across-run store is available.

## 2026-12-18: Paper 13 editorial revision and exact lookup

- Pinned the December 17 editorial revision at main snapshot `da62802`
  as `paper-13-dec17-revision`: 34 mathematical statements, three numbered
  definitions, three examples and two unnumbered definitions. Added 42
  locator candidates and 24 edition-scoped explicit TeX reference edges.
  Public inventory: 329 locators in nine tracks and 222 explicit edges.
- Exact lookup by TeX label or indexed printed number requires the source
  track. In the editorial revision, 4.3 finds Postorder savings, not the
  former Lemma 4.3; the former lemma is now a displayed equation and is
  not a numbered statement. The Boolean corollary moved from 8.1 to 3.7,
  and the cap corollary no longer returns a locator in this revision.
- The Evidence theorem still has number 2.6, but the new editorial record
  carries no Lean status, as none was re-audited for this snapshot.
  The 37 mappings previously attached to the frozen Stage 9 track are
  unchanged. The new numbering metadata records its exact source line.
- Regenerated both new artifacts byte for byte, ran 21 tests, and verified
  exact lookup through the CLI. Next: add source-verified structured
  statements for the editorial track and run independent retrieval
  judgments; continue bounded private intake and OCR testing separately.

## 2026-12-18: source-checked summaries and recall without numbers

- Added assumptions and conclusions for six statements in the pinned
  `paper-13-dec17-revision` track, including Evidence, Boolean tests,
  the DFA decision bound, and Local period. These are source-inspected
  paraphrases, not new proof audits. No references, locations, Lean tags,
  or edition pins changed. Public inventory remains 329 locators.
- In a fixed eight-query, single-edition pilot, the existing any-token
  search went from 2/8 to 6/8 in the first five results, and from 1/8
  to 5/8 at rank one. The two unannotated targets stayed outside the top
  five. Query wording and expected labels were fixed before writing the
  summaries, but the same worker prepared both. This is a pilot, not
  independently judged recall or a claim of corpus-wide improvement.
- Regenerated the snapshot and the pilot result, and ran 21 tests.
  Next: the live TeX has changed since this pin; compare the intervening
  changes and index a new edition without transferring audit status.
  For retrieval, get a separate set of judgments before changing ranking.

## 2026-12-19: private PDF inventory and bounded intake

- Added an aggregate-only command for a private database. It distinguishes
  source keys from distinct byte hashes and counts pages and candidate rows
  per key. It excludes non-PDF entries, exposes no identifiers, and does
  not claim across-run history. The persisted fixture checks aliases,
  an unchanged replay, and rejection of an incorrect hash on a warm cache.
- Three private connector PDFs matched their pinned catalog checksums.
  The local database contains three distinct hashes, 24 page observations
  (all with extractable text), and 34 candidate rows. These are batch
  counts, not cumulative distinct totals. No restricted files are committed.
- The CLI was checked against that database after reopening it. All 22
  regression tests passed. Next: use the count command on an existing
  authorized persistent database if one becomes available; otherwise keep
  batches separate. For public lookup, pin the newer Paper 13 source
  without transferring old audit metadata.

## 2026-12-20: bounded private intake and audited Paper 13 edition

- From the unchanged private catalog, checked three connector PDFs against
  their declared SHA-256 values and indexed them locally. The reopened
  database contains three distinct hashes, 48 page observations (none
  textless), and 78 numbered candidates; replay kept the totals unchanged.
  These are batch counts only, not a cumulative inventory or a statement
  audit. No private files, extracted text, or identifiers are committed.
- Added a separate CP320 track: 42 source locators, 34 pointers to the
  pinned formal audit, and 24 edition-scoped explicit TeX reference edges.
  Confirmed active TeX is identical at the manuscript and audit pins.
  The earlier snapshots and their independent audit status are unchanged.
  Public inventory: 371 locators across ten tracks and 246 explicit edges.
  The pointers lead to audited coverage, not necessarily a single Lean
  declaration, and attach only to this exact edition.
- Verified edition-scoped exact lookup, regenerated both artifacts byte
  for byte, and ran 24 tests. Next: benchmark cross-edition retrieval with
  separately written judgments and a wrong-edition distractor; continue
  separately scoped private batches and label another scanned PDF sample.

### Formal-exposition edition: renumbering safeguard

- Indexed the separate manuscript at `f5132d1`: 46 locators, including
  45 numbered items, and 27 explicit TeX edges. Reconstructed §2 numbers
  from the shared section counter and checked all 15 against the pinned
  revision note; later numbers match the CP320 track. The index is now
  417 public locators and 273 explicit edges across eleven edition tracks.
- Exact lookup tests distinguish CP320 2.6 (Evidence) from exposition 2.6
  (non-adjacency), and CP320 2.10 (DFA corollary) from exposition 2.10
  (two-typings example). Evidence is 2.9 and the DFA corollary is 2.15
  in the exposition. No Lean status is transferred, and Lean was not run.
- Regeneration and 26 tests passed. Next: independently written
  assumption/conclusion retrieval judgments with these edition collisions
  as distractors. Private batch counters are unchanged in this step.

## 2026-12-21: bounded private intake and replay

- Attempted five connector entries in a new bounded catalog range.
  Three PDFs passed SHA-256 checks against the pinned catalog. Two
  returned Not Found through this connector; their availability through
  other authorized sources remains unknown.
- Reopened the private SQLite index and replayed all three source keys.
  Before and after: three distinct in-batch byte hashes, 49 page
  observations with extractable text, and 79 candidate locators.
  The observations are not a cumulative distinct-source count, a recall
  estimate, or a mathematical audit. No restricted bytes, catalog
  entries, extracted text, or identifiers are included here.
- All 26 KTI regression tests passed. Public locator, edge, and edition
  counts are unchanged. Next: check a disjoint bounded range and
  independently label a new public scanned sample before testing OCR.

### December 20 manuscript revision: same label and number, different text

- Indexed the separate `f7d1185` source revision, following the PDF refresh
  at `cdab4b6`. Added 46 locators and 27 explicit TeX reference edges.
  Public inventory: 463 locators and 300 edges across twelve tracks.
- Checked both sources: Geometry and short witnesses is **2.5** in both
  exposition tracks (2.4 is the size-and-thickness definition).
  The English anchor moves from line 528 to 499; the revised Japanese
  anchor is line 227. Part (a) now explicitly gives indexed subwords,
  the separating word, and the induced context. Same-number lookup
  returns distinct source pins; no Lean status transfers.
- Checked exact lookups for Evidence (2.9) and the regular-language
  test (2.15). Both revised artifacts regenerate byte for byte and all
  28 tests pass. This is a source and locator check, not a proof audit
  or a Japanese semantic-retrieval benchmark.

## 2026-12-22: cross-edition lexical baseline

- Eleven catalog lookups across two bounded ranges did not return PDFs
  through the connector. No new private data was indexed, and no claim
  is made about other routes or catalog completeness.
- Added a [six-query baseline](benchmarks/edition-retrieval-results.json):
  three questions in Japanese and three in English, all targeting the
  frozen December 20 Paper 13 track. Targets were set before running
  search. All three exact-number controls passed, including two
  wrong-number distractors and same-number Geometry in two editions.
- Existing any-token search returned no results for the three Japanese
  queries. No query found the required edition and statement in the
  top five, even with an explicit edition filter. One unscoped English
  query found the correct TeX label at rank two, but in the wrong
  edition. This is a small diagnostic, not a corpus-wide estimate.
- Ranking and index content were left unchanged; the report regenerates
  byte for byte and all 28 regression tests pass. Next: add
  source-checked bilingual terminology for this track, then test on
  newly worded queries as well as this fixed development set.

## 2026-12-24: Japanese retrieval primitive, fixed evaluation corpus

- The previous day's local pilot did not reach a GitHub branch. Rebuilt
  its edition-scoped Japanese character-pair lookup as opt-in `--ja`;
  it requires a source key, so old editions cannot silently satisfy the
  result. Tests cover wrong-edition, unrelated, and empty/single-character
  queries. This is lexical overlap, not language/meaning understanding.
- Bound the #903 benchmark to a hashed corpus manifest; the recorded
  results regenerate byte for byte even after new editions are added.
- Five bounded private catalog lookups returned no PDFs via the
  connector. No new private intake. The current public snapshot is
  unchanged; next checkpoint will add the new bilingual manuscript pin.
- All 29 regression tests pass.

### Rebuilt prototype on the December 23 manuscript

- Pinned the latest TeX at `bac43d4` after the binary-operator and
  all-letter-assignment statements were added. Independently
  reconstructed section-shared numbering in English and Japanese;
  48 environments (47 numbered) agree in kind, label and order.
  Added 48 locators, Japanese anchors and 35 explicit TeX links.
  The public inventory is 511 locators across 13 tracks and 335 edges.
  The earlier local December 22 trial is not represented as merged.
- Four records have bilingual source-checked summaries. Definition
  2.8 distinguishes fixed grammar outputs in identification from
  fixed generated language in semantic locking under every
  finite target-only continuation, including empty. The geometry
  lemma now states context replacement explicitly; its proof
  establishes disjoint intervals and nonempty gaps. No audit transfer.
  The new binary operator (3.6) and all-letter assignments (4.5) have
  checked lookup anchors; the DFA test moved from 2.15 to 7.8.
- On the pinned scope the fixed eight-query development pilot:
  English-heading lexical lookup 0/8, bilingual annotations with
  ordinary lexical lookup 4/8, bilingual lane 8/8 top-five hits
  (7/8 rank-one). All four Japanese queries found the target at
  rank one. This is targeted development, not independently judged
  performance or a proof audit. New held-out questions remain needed.
- Both index artifacts and two evaluation reports regenerate byte for
  byte; 31 regression tests pass. Next: extend paraphrases primarily
  beyond the four development targets, measure on separately prepared
  questions, and keep edition provenance and private material separate.

## 2026-12-25: repair hypothesis-text indexing, including existing databases

- Reproduced a silent failure on the December 23 source: the complete
  string-valued assumptions of `th:main` were indexed as individual
  characters. The scoped word query `alphabet` in the assumptions
  field returned no result before the fix, despite the source record.
- Normalize scalar text and legacy lists through one insertion function
  shared by ingestion and migration. Schema version 2 repairs existing
  version-1 FTS rows from persisted locator JSON after the visibility
  check, within one transaction. No source re-ingestion is needed;
  locators, formulas, source hashes, metadata and privacy policy are
  unchanged. A failed migration rolls back.
- Fresh and reopened public/private database regressions cover the
  original failure, unchanged-checksum cache, legacy lists, absent
  fields, exact formula retrieval, wrong-visibility rejection and
  atomic rollback. All 34 regression tests pass.
- The original eight-query December 23 development pilot still finds
  every target in the top five; the English evidence query improves
  from rank two to one, so all eight are now rank one. The three
  earlier lexical benchmark reports reproduce unchanged. These are
  regression results on existing queries, not independent validation.
- Public inventory unchanged (511 locators, 13 tracks, 335 explicit
  edges); no proof audit or new private material in this checkpoint.
  Next: separately labelled queries for unannotated statements and
  current-edition alignment, plus bounded private intake if accessible.

### Bounded private recheck

- Five catalog paths attempted; four retrieved PDFs independently matched
  their catalog SHA-256 hashes in the pinned catalog. All four distinct
  byte hashes were indexed in a fresh private database: 212 page
  observations, one page without extracted text, zero numbered-location
  candidates with the current extractor. A zero candidate count is not a
  proof that there are no numbered results in these works.
- Closed and reopened the private database; the aggregate counts and
  cached source replay were unchanged. The fifth connector lookup failed;
  no claim of global inaccessibility. No private PDF, catalog, raw text,
  identifier, or database is published. These are batch observations,
  not a cumulative total and not a verified estimate of corpus coverage.
- Next private pass: sample independently labelled pages from a
  mathematical source and distinguish work-level acquisition from claim
  extraction, especially for sources with no matched headings.

## 2026-12-26: latest revision, edition isolation and private intake

- Pinned the live TeX tree at `cfb03d2426cf9f04f55d4b7c23b87f13471c8a27`.
  This is a further revision beyond the December 25 41-entry editorial
  crosswalk: the main condition is now called TC(s), the title and
  proof of the short-powers lemma have changed, and the English/Japanese
  rosters contain 40 matching numbered entries (one without a TeX label).
  All 18 reachable TeX blobs were checked against their Git object hashes.
  Added a new source track, 40 locators and 37 explicit TeX edges:
  551 public locators across 14 tracks and 372 edges.
- Of 36 shared printed numbers with the December 23 edition, 26 have
  different explicit labels on both sides. Exact controls: 2.6 is
  non-adjacency in the earlier version but Evidence in the current
  version; the old Boolean-tests corollary resolves only on the old track.
  No audit status is transferred. New short-powers lemma 6.7 is at English
  period.tex:249 and Japanese period.tex:118, with bound
  O_{s,w}(H_ht N_nt^2 Lambda_red^3) within a shortest completion.
- Four source-inspected bilingual paraphrases cover transient commutation,
  Evidence, Short completions, and Short powers. A six-query targeted
  development diagnostic (including a previously prepared bilingual
  question about shortest-completion powers) improved from 3/6 top-five,
  no rank-one hits, with headings only, to 6/6 rank-one.
  Both arms load the earlier edition as well. Four edition controls pass.
  Queries are not independent evaluation; no mathematical audit is implied.
- Bounded private batch: three connector paths attempted, two PDFs retrieved
  and independently matched the pinned catalog hashes. Two distinct
  hashes, 410 page observations, 14 textless pages, 655 numbered-location
  candidates with the current extractor. Closed/reopened the private DB and
  replayed cached sources with unchanged counts. These counts are not
  cumulative and the candidates have not been individually checked.
  No private source content, identifiers or database are committed.
- All 36 regression tests pass; current artifacts regenerate byte for byte.
  Next: independently label a fresh mathematical PDF page sample before
  evaluating the extraction, and broaden current-edition annotations
  without treating tuned queries as an independent benchmark.

## 2026-12-27: new second-hole statement and another pinned edition

- Main TeX pinned at `d4e097ccd6339861451993b66943c54cda362f75`.
  English/Japanese inventories match in ordered labels, kinds and
  all 41 numbers; one example lacks a TeX label. Verified all 18 input
  blobs against their Git hashes. Added 41 locators and 35 explicit
  reference edges (592 records, 15 tracks, 407 edges overall).
- New Proposition 5.6 (price of a second hole) has EN completion.tex:326
  and JA completion.tex:195; its hypothesis about intersection with
  equal blocks is retained. Earlier 3.10 is Lemma on texts, current
  3.10 is the reduced-data proposition. Both edition controls and
  absence of Proposition 5.6 in the earlier track are tested.
- Three source-checked bilingual paraphrases. Targeted three-query
  diagnostic improves 1/3 top-five to 3/3 rank-one; includes a prior
  suggested question about the bound on disjoint aligned intervals.
  Not an independent retrieval evaluation or mathematical audit.
- CP325 is a real later Lean audit on source `074a65a`, NOT on this
  newer pin: compare found substantive TeX differences and the new
  Proposition 5.6. Do not transfer audit mappings merely by label.
  Next add a separately pinned CP325 audit crosswalk after checking
  its exact source and proof commits; CP323 likewise applies only
  to its verified edition, not to the current changes.
- Three private connector PDFs matched catalog hashes for the updated
  173-entry catalog. Fresh private index: three distinct byte hashes,
  36 page observations, no textless pages and 33 numbered candidates.
  Reopened and replayed exact sources; counts unchanged. Noncumulative,
  unreviewed candidates; no private identifiers, text or PDFs published.
- All 38 regression tests pass; records, edges and report regenerate.

### Claim-specific historical audit linkage (CP323)

- Linked only Lemmas 6.5–6.7 of the December 26 KTI track
  (`cfb03d2`) to CP323. The active English/Japanese TeX tree has
  exactly 18 identical blob hashes at the audited source `7dc4ad0`.
  The source pin, crosswalk commit `321b9afe`, proof commit `02a7000`
  and successful CI run 51785438417 are separately recorded.
- The mapping for 6.6 is `four_edge_paths`, not the older result
  reached by the reused label. The wider formal fringe bound (6B
  rather than 2B) and the slot-minimality premises are explicit.
  No claim about the displayed slot-sum; no Lean rerun or independent
  audit of the existing AI-produced correspondence.
- Added negative controls for wrong source, mismatched proof record,
  and stale witness. Mapping changes only three historical records;
  the new 41-entry track remains untagged. The count of edition-specific
  records linked to Lean is now 76, not 76 unique audited theorems.
  Updated the frozen Dec26 diagnostic's input hash; its ranks are unchanged.
  All 39 regression tests pass.

## 2026-12-28: bounded private ingestion and CP325 edition linkage

- Three connector PDFs passed SHA-256 verification against the unchanged
  pinned 173-entry private catalog. Fresh restricted SQLite index: three
  distinct byte hashes, 98 page observations (six textless), and 126
  numbered-location candidates. Reopening and replaying all three source
  keys preserved the aggregate counts. No private source, identifier,
  extracted text, PDF or database is published. These are per-batch counts,
  not cumulative coverage; textless pages remain unsearched.
- Added the actual CP325 audited manuscript track at
  `074a65a20be39792331b0e48a62ecedca1c60852`: all 18 active bilingual
  TeX blob hashes equal those at the audit merge `ea24968e`.
  The 40 numbered source locators match the pinned bilingual crosswalk
  (31 mathematical statements, seven definitions, two examples).
  Links attach only to the 31 mathematical rows, preserving the
  recorded scope and limitations. Proof commit `805bed377473b1a5fdc46a929758637606fa5529`
  and successful GitHub Actions run 51963834752 were checked.
  The general semantic-lock existence theorem is a running-prose passage
  in the audit, not a 41st numbered claim; it requires nonempty language,
  encodable data and identification on every text, fixes the denoted
  language rather than grammar and supplies no quantitative cost bound.
  This is linkage to an existing AI-reviewed crosswalk, not a fresh Lean
  execution or independent mathematical audit. Later versions get no
  audit status by inheritance.
- Added 35 explicit TeX edges; overall 632 public locators across 16
  tracks, 442 edges, 107 edition-specific mathematical records with
  audit pointers. These do not count unique mathematical theorems.
  All 41 regression tests pass; regenerated records and edges match.
- Next: independently label a fresh scanned mathematical PDF sample;
  continue bounded private intake and compare newer manuscript changes
  before indexing; do not confuse new source pins with proof audits.

## 2026-12-29: private scan gap and two edition-specific Paper 13 tracks

- Three connector PDFs matched the unchanged pinned private catalog
  hashes. Fresh private database: three distinct byte hashes, 26 page
  observations, 17 textless pages, 12 numbered candidate locators.
  Reopening and replaying preserved all aggregate counts.
- On two selected image-only pages of one Japanese mathematical source,
  visually labelled one numbered lemma and no other numbered mathematical
  headings (excluding the unnumbered example and section heading).
  The native text extractor had zero searchable pages and no headings
  on this sample: 0/1 recall, zero false positives, no OCR claim.
  Local Tesseract has only English and orientation detection data; no
  Japanese OCR evaluation was performed. This is a two-page diagnostic,
  not corpus-wide recall. No private metadata, PDF, text, image or
  database is published; all counts are batch observations.
- Added `paper-13-cp328` at `6478503df2ff7044eccd56785632e63f6b06ba73`.
  All 20 active EN/JA TeX blob hashes match audit merge `acf7990b`.
  Its 41 numbered entries match the historical crosswalk; 32 mathematical
  records point to its existing verification. Verified prior successful
  run 52152273146 on proof `5fb7656b0a61b46779ee38942128d5efe94313bb`.
  The arbitrary trim MCFG scope includes empty components; section 5.2
  constants and the unnumbered table test have documented limitations.
  This is not a fresh Lean run or independent audit.
- The newly revised TeX is materially different from CP328. At main
  checkout `812e5469772b378ad6bcfeabdb029c3ef0720317`, all 20 active
  TeX blobs exactly match CP331 proof commit
  `0c49f5b72f1aba272bf33b72d706c451c59ae792`. Added the distinct source
  `paper-13-dec29` at that proof commit: 40 bilingual numbered locators.
  CP331's successful CI run 52306535804 (324 regressions, 2996 axiom
  queries) is confirmed. Its literal crosswalk names the earlier source
  `a5115ff1` and describes later changes; no per-record Lean links are
  attached to the new KTI track yet. The existing Lean verification
  record remains intact. Next check its composite crosswalk and exact
  changes claim by claim rather than copying CP328 links.
- Edition controls distinguish CP325 2.7 (patterns) from CP328 2.7
  (Evidence); CP328 3.7 (fixed-rank proposition) from latest 3.7
  (binary form). Both current tracks locate 8.2, not the retired 8.3
  research result, and the earlier track still carries its own scope.
  Added 68 explicit TeX edges overall. Public index now 713 locators,
  18 edition tracks, 510 edges, 139 edition-specific mathematical
  records linked to audits. All 43 tests passed and four regenerated
  artifacts match byte for byte.
- Next: verify CP331 claim-specific links using the literal crosswalk,
  older crosswalk and exact newer TeX; pursue Japanese scan coverage
  only with available authorized OCR, and continue bounded private intake.
