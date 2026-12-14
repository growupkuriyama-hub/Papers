"""Run from a Paper 13 checkout with the specified mathlib toolchain."""
from pathlib import Path
import hashlib
import subprocess
import sys

here = Path(__file__).resolve().parent
form = here.parents[1] / "formalization"
targets = ["P13." + x for x in (
    "MultiCompletion", "GeneralOneHoleCompletion", "DiagonalDegreeEight",
    "ExchangeAsymptotic", "IndependentCompletionClassification", "MainEvidenceBoundary")]
if len(sys.argv) == 1:
    subprocess.run(["lake", "build", *targets], cwd=form, check=True)
    data = subprocess.check_output(["lake", "env", "lean", "-DwarningAsError=true",
                                    str(here / "Check.lean")], cwd=form, text=True)
else:
    data = Path(sys.argv[1]).read_text()

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

types, deps = {}, {}
for row in data.splitlines():
    tag, name, value = row.split(" ", 2)
    if tag == "TYPE":
        types[name] = hashlib.sha256(value.encode()).hexdigest()
        deps[name] = set()
    elif tag == "DEP":
        deps[name].add(value)
    else:
        require(tag == "REACH", row)

expected = {}
for row in (here / "types.txt").read_text().splitlines():
    name, old, integrated, digest = row.split()
    expected[name] = digest
    print(name, "baseline", old, "integration", integrated, "current", len(deps[name]))
require(len(types) == 13 and types == expected, "theorem type or axioms changed")
a,b,c = [deps["P13.OneHole." + s] for s in
         ("guarded_group_bound", "RetainedFamily.count", "DiagonalSites.actual_batch")]
require("P13.OneHole.shifted_sites" in a & b, "shared argument missing")
for group, names in [(a, ["exchange_ac", "ranked_guarded_display"]),
                     (b, ["RetainedFamily.display", "RetainedFamily.context_before"]),
                     (c, ["batch_code", "collect_batch", "literal_batch_replay",
                          "collected_batch_strict", "collected_batch_type"])]:
    for s in names:
        require("P13.OneHole." + s not in group, "old path reachable via " + s)
print("Shared applications and actual batch, union", len(a | b | c))
print("PASS. All 13 type and axiom fingerprints match the original.")
