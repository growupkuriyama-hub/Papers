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
