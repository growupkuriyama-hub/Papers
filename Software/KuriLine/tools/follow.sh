#!/usr/bin/env bash
# KuriLine の最新版に入っている KuriTexWork が、今のソースより古いかを調べ（look）、古ければ次の版を作る（release）
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"; rel=Software/KuriLine/releases; W=Software/KuriTexWork
parts=("$W/android/src" "$W/android/static" "$W/android/build.mjs" "$W/android/package.json" "$W/android/package-lock.json" "$W/android/release.json" "$W/src/common")
key() { for p in "${parts[@]}"; do git rev-parse "$1:$p" 2>/dev/null || echo "なし"; done | sha256sum; }
last() { ls "$rel" | sed 's/.json$//' | sort -V | tail -1; }
# 配布した版のタグは、その版を組み立てたコミットを指す
tag() { git fetch -q --depth 1 --filter=blob:none origin "refs/tags/kuriline-v$1:refs/tags/kuriline-v$1" 2>/dev/null; }
behind() { v="$(last)"; if ! tag "$v"; then echo "KuriLine v$v はまだ配布の途中です" >&2; return 1; fi; [ "$(key HEAD)" != "$(key "kuriline-v$v")" ]; }
case "$1" in
  look) if behind; then echo "behind=true"; else echo "behind=false"; fi ;;
  release)
    tested="$GITHUB_SHA"; git config user.name "github-actions[bot]"; git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
    for _ in 1 2 3 4 5; do
      git fetch -q --depth 1 origin main; git reset -q --hard origin/main
      if [ "$(key HEAD)" != "$(key "$tested")" ]; then echo "試験のあとで KuriTexWork がまた変わりました。次の実行に任せます"; exit 0; fi
      if ! behind; then echo "もう最新です"; exit 0; fi
      new="$(python3 Software/KuriLine/tools/next_release.py "$rel" "$W/android/release.json")"
      git add "$rel/$new.json"; git commit -qm "KuriLine v$new: 最新の KuriTexWork を入れる（自動）"
      if git push -q origin HEAD:main; then gh workflow run kuriline-release.yml --ref main; echo "KuriLine v$new の配布を始めました"; exit 0; fi
      sleep 5
    done
    echo "::error::main に書き込めませんでした"; exit 1 ;;
esac
