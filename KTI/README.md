# KTI: Kuriyama Theorem Index

Machine-oriented discovery of mathematical claims, with precise source
locations and explicit verification states. No web interface. Read
[AGENTS.md](AGENTS.md) for the shortest workflow and [PROGRESS.md](PROGRESS.md)
for the distinction between candidates, checked statements and audited proofs.

## Public search

Python 3.10+ with SQLite FTS5. From the Papers root:

```sh
python3 KTI/kti.py --db /tmp/kti.sqlite curated KTI/records/papers-01-13.jsonl
python3 KTI/kti.py --db /tmp/kti.sqlite search 'minimum image size' --field conclusion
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
whether the assumptions of a theorem are met.

## Private corpus

Only process a locally authorized checkout or authorized copies. A batch
ingestion requires PyYAML, Poppler and a pinned Research-Library catalog:

```sh
umask 077
python3 KTI/kti.py --private --db /path/to/private/kti.sqlite catalog \
  /path/to/Research-Library /path/to/Research-Library/catalog.yaml
```

Do not place the database, PDFs, extraction output, or catalog in the public
repository. PDF ingestion requires the private flag and verifies a SHA-256
before calling Poppler. It stores the candidate heading label and page/line
locator, **not** the full raw text. Failed entries are emitted as not
processed. Hash-identical inputs are skipped; unexpected hashes never silently
replace results. A PDF page number is 1-based and is not inferred to be the
printed or anthology page. Access to the private PDFs still requires the
source repository permissions.

Candidate extraction handles line-start numbered environments only and
can miss split headings, OCR scans and unnumbered claims. No candidate
is promoted by extraction. See [schema/record.md](schema/record.md).
