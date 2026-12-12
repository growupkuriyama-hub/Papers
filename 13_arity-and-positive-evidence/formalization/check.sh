#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
lake build P13
for f in ./*Smoke.lean; do
  lake env lean -DwarningAsError=true "$f"
  printf 'PASS %s\n' "$f"
done
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT HUP INT TERM
lake env lean -DwarningAsError=true Audit.lean >"$audit"
cat "$audit"
if grep -Eq 'sorryAx|(^|[[:space:]])(warning|error):' "$audit"; then
  exit 1
fi
