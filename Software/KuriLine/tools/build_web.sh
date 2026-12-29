#!/usr/bin/env bash
# KuriTexWork（../KuriTexWork/android）の組み込み版を作り、app/webassets/ktw に置く。要 Node.js 22
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"; src="$here/../KuriTexWork/android"; out="$here/app/webassets/ktw"
cd "$src"; [ -d node_modules/pdfjs-dist ] || npm ci
EMBED=1 OUT="$out" node build.mjs
commit="$(git log -1 --format=%h -- "$here/../KuriTexWork/android" "$here/../KuriTexWork/src/common" "$here/../KuriTexWork/config")"
node -e 'const fs=require("fs");fs.writeFileSync(process.argv[1]+"/embed.json",JSON.stringify({version:JSON.parse(fs.readFileSync("release.json","utf8")).version,commit:process.argv[2]})+"\n")' "$out" "$commit"
