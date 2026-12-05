#!/bin/sh
# Re-run every experiment into results_rerun/ and compare with results/.
set -e
cd "$(dirname "$0")"
mkdir -p ../results_rerun
python3 e1_e3_e4.py ../results_rerun/e1_e3_e4.json > /dev/null
python3 e2_weber.py ../results_rerun/e2_results.json > /dev/null
python3 e2b_asymptotic.py ../results_rerun/e2b_asymptotic.json > /dev/null
python3 e2c_alt.py ../results_rerun/e2c_alt.json > /dev/null
python3 e5_converse.py ../results_rerun/e5_converse.json 2000 > /dev/null
python3 e6_mdl.py ../results_rerun/e6_mdl.json > /dev/null
for f in ../results/*.json; do
  b=$(basename "$f")
  if cmp -s "$f" "../results_rerun/$b"; then echo "IDENTICAL $b"; else echo "DIFFERENT $b"; fi
done
