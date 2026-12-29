#!/bin/bash
# 正式版の作成（Linux / macOS / Claude や ChatGPT の実行環境用）。Node.js 22 以降と Go 1.27 以降が必要
# 拡張機能と Windows 用 exe をビルドし、最後に release.json を作る
set -euo pipefail
cd "$(dirname "$0")/web"
npm ci
node build.mjs ../../extension ../../LICENSES/npm
(cd ../host && go vet . && CGO_ENABLED=0 GOOS=windows GOARCH=amd64 go build -trimpath -ldflags "-s -w" -o ../../native-host/bin/kuritexwork-host.exe .)
node release.mjs ../..
echo "完了: release.json を作成しました"
