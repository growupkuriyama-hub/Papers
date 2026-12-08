# VERIFICATION — 論文10 Round 1（2026-12-05 実測）

## Git
- リモート：`https://github.com/growupkuriyama-hub/Papers.git`
- 基点（`git ls-remote` 実測）：`refs/heads/main` = `5650967c931528ff4e1b2e71df46ddaf807884fc`
- 作業ブランチ：`10/claude-research-round1-2026-12-05`（ローカル）。リモートには**存在しない**。
- push：`git push -u origin 10/claude-research-round1-2026-12-05` → `403`（"growupkuriyama-hub/Papers is not in this session's authorized repository set"）。push 用アクセスの付与要求も環境の権限判定で拒否。再試行・迂回なし。
- 論文10以外の変更：`git diff --name-only <base> HEAD` で論文10ディレクトリ外のファイルは **0 件**。

## Bundle 往復検証（VERIFICATION.md をコミットする直前の HEAD `307a4d0` で実施）
1. `git bundle create pre.bundle 10/claude-research-round1-2026-12-05 ^5650967…`（基点を前提とする incremental bundle）
2. `git bundle verify` → OK（前提コミット 5650967 を表示）。
3. 新規 clone（基点を含む）へ `git fetch pre.bundle <branch>:refs/heads/verify` → fetched HEAD = local HEAD = `307a4d0bf3b8aa095a1afda6c59592d9fb1788d8`、tree 一致。
4. 復元 clone で `python3 -I tools/exp_representatives.py` → 保存済み出力と**完全一致**。
5. 復元 clone で `python3 -I tools/exp_learning.py` → 全判定（True/False、サイズ、個数）一致。差分は (i) 実行時間、(ii) E3'' で最初に表示される違反ペアの選択（Python の set 反復順が hash ランダム化に依存）のみ。違反の有無は同一。
6. 復元 clone で `latexmk -pdf` → 成功、10 頁。

## 最終アーカイブ
最終 bundle（本ファイルのコミットを含む）と ZIP のハッシュは自己参照を避けるため**アーカイブ外の最終報告**に記載する。最終 bundle についても同じ往復検証（verify、fetch、HEAD/tree 一致）を行い、結果を最終報告に記す。

## LaTeX
- `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`：成功。10 頁。未定義参照・引用なし。Overfull hbox 3 件（11.2pt, 3.2pt, 9.9pt）。bibtex 不使用（thebibliography 埋め込み）。
- ビルド中間ファイルは `.gitignore` 済み。`main.pdf` はリポジトリの慣例（他論文も main.pdf をコミット）に従いコミット。
