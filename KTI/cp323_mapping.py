"""Claim-specific pointers to CP323; no new proof audit is performed."""
import subprocess

SOURCE = "paper-13-dec26"
EDITION = "cfb03d2426cf9f04f55d4b7c23b87f13471c8a27"
AUDITED_SOURCE = "7dc4ad08903ef87d6983a3965415c71e27906896"
CROSSWALK_COMMIT = "321b9afe7446d7dfc7f80970415a8834bc5facdc"
PROOF_COMMIT = "02a7000bcc54bea2a531895c322b6a67dcbee49f"
RUN = 51785438417
ROOT = "13_arity-and-positive-evidence"
COVERAGE = ROOT + "/formalization/COVERAGE_DEC25.md"
REPORT = ROOT + "/formalization/checkpoints/323-dec25-cut-records-and-paths.md"
# Scope is recorded explicitly, not inferred from a reused label.
TARGETS = {
    "lem:short": ("6.5",61,["repeated_cut_records","interval_change"],
                  "IntervalMinimum on the slot/subtree; printed cut-record count."),
    "lem:fewsites": ("6.6",62,["four_edge_paths"],
                     "Four-edge path argument, fringe bound at most 6B in Lean versus 2B in text; asymptotic order only."),
    "lem:powerbound": ("6.7",63,["path_window","path_power_bound"],
                       "SlotMinimum hypothesis; explicit constant depends on semigroup size and word length."),
}

def bind(rows, coverage, report, source_blobs, audited_blobs):
    if source_blobs != audited_blobs or len(source_blobs) != 18:
        raise ValueError("active bilingual TeX differs from CP323 source")
    if (AUDITED_SOURCE not in coverage or AUDITED_SOURCE not in report
            or PROOF_COMMIT not in report or str(RUN) not in report):
        raise ValueError("incorrect audit record")
    seen = set()
    for row in rows:
        if (row["source"],row["edition"]) != (SOURCE,EDITION):
            raise ValueError("wrong edition for CP323 mapping")
        label=row["locator"].get("label")
        if label not in TARGETS:
            continue
        number,line,witnesses,scope=TARGETS[label]
        if (label in seen or row["locator"].get("printed_label") != number
                or row["kind"] != "lemma" or "lean" in row):
            raise ValueError("unexpected audited locator")
        line_text=coverage.splitlines()[line-1]
        if not line_text.startswith(f"| {number} | `{label}` |") or any(
                f"`{name}`" not in line_text for name in witnesses):
            raise ValueError("stale audit witness anchor")
        row["lean"] = dict(status="mapped_via_audited_coverage",
                           coverage=COVERAGE,coverage_line=line,
                           statement_number=number,audit_report=REPORT,
                           verified_baseline=CROSSWALK_COMMIT,
                           audited_source=AUDITED_SOURCE,proof_commit=PROOF_COMMIT,
                           workflow_run=RUN,witnesses=witnesses,scope=scope,
                           correspondence="AI crosswalk; not independently reviewed",
                           source_match="identical 18 active English/Japanese TeX blobs")
        seen.add(label)
    if seen != TARGETS.keys():
        raise ValueError("missing CP323 target")
    return rows

def checked_bind(repo, rows):
    def git(*args):
        return subprocess.check_output(["git","-C",str(repo),*args],text=True)
    def blobs(rev):
        # Only entrypoint-level English and Japanese files, not archives.
        out={}
        for dir in (ROOT,ROOT+"/japanese"):
            for line in git("ls-tree",f"{rev}:{dir}").splitlines():
                meta,name=line.split("\t",1)
                if name.endswith(".tex") and meta.split()[1]=="blob":
                    out[f"{dir}/{name}"]=meta.split()[2]
        return out
    return bind(rows,git("show",f"{CROSSWALK_COMMIT}:{COVERAGE}"),
                git("show",f"{CROSSWALK_COMMIT}:{REPORT}"),
                blobs(EDITION),blobs(AUDITED_SOURCE))
