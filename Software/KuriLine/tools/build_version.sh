#!/usr/bin/env bash
# 指定した版の、署名なしの APK を作る。使い方: build_version.sh 版 prod|trial 出力先
# releases/<版>.json に source（コミット）があれば、そのときのソースから作る。あとから直したソースで、古い番号の版を作らないため
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"; v="$1"; kind="$2"; out="$3"; Kind="${kind^}"
src="$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1],encoding="utf-8")).get("source",""))' "$here/releases/$v.json")"
if [ -n "$src" ]; then
  root="$(git -C "$here" rev-parse --show-toplevel)"; w="${RUNNER_TEMP:-/tmp}/kuriline-$src"
  if [ ! -d "$w" ]; then
    git -C "$root" cat-file -e "$src^{commit}" 2>/dev/null || git -C "$root" fetch -q --depth 1 --filter=blob:none https://github.com/growupkuriyama-hub/Papers "$src"
    git -C "$root" worktree add -q --no-checkout --detach "$w" "$src"; git -C "$w" sparse-checkout set --no-cone '/Software/'; git -C "$w" checkout -q
    "$w/Software/KuriLine/tools/build_web.sh"
  fi
  here="$w/Software/KuriLine"
elif [ ! -f "$here/app/webassets/ktw/index.html" ]; then "$here/tools/build_web.sh"; fi
cd "$here"; ./gradlew --no-daemon -q ":app:assemble${Kind}Release" -PkurilineVersion="$v"
cp "app/build/outputs/apk/$kind/release/app-$kind-release-unsigned.apk" "$out"
