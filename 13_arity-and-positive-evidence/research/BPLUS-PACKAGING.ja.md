# 論文13 B+構成への再編成（2026-12-15）

著者が選択した B+ 案：主分類に集中し、定量的に重要な次数8と独立検査の次数下界を残す。目的は査読負担の削減であり、研究成果の撤回ではない。

## 原本の保全

- 基準 main: `d0a30335935fb22792d2d31acc7045c7c8cc0ceb`（英日PDF更新済みのStage 7完全版）。
- 退避先: [archive/pre-bplus-d0a3033/](archive/pre-bplus-d0a3033/)。
- スナップショットの Git tree SHA: `7ae02df7ec7412a88c4024338bfabd26d5d8df4b`。基準版の英日TeX・PDF・README・PAPER.yaml・AUDIT・checksをblob/treeのまま複製した。研究と形式化は既存の正本ディレクトリにそのまま残す（基準コミットからも参照可能）。
- [基準コミットの原本](https://github.com/growupkuriyama-hub/Papers/tree/d0a30335935fb22792d2d31acc7045c7c8cc0ceb/13_arity-and-positive-evidence)。
- 退避先の旧原稿を現在のTeXの入力にしない。旧版と新版の数式・補題番号は一致しなくてよい。

## 採否表

| 成果 | B+での扱い | 完全版での所在 |
|---|---|---|
| 一穴の必要十分条件、指数下界 | 維持 | classification, growth, period, obstruction |
| 二穴の一様簡約、短い充足 | 維持 | growth, completion |
| 独立正則検査と同時充足の分類 | 維持 | classification, growth, completion, period, obstruction |
| 特性標本、意味的固定列、代表元、包含強制、ランク別保証 | 維持 | learning |
| ブール判定・包含・等価性の決定可能性 | 系として維持、自己完結の既存証明を残す | comparison: th:boolean |
| 認識射に依存しない条件とその決定可能性 | 維持、可換語の定理と正則言語包含で短く証明 | comparison: cor:intrinsic |
| 対角での次数8 | 維持 | degree: prop:degree |
| 独立検査に一様な次数がないこと | 維持、重みの整除に関する旧証明(i)の議論を系の中へ移し自己完結させる | shape: cor:radix → degree |
| 局所群での二次上界、線形因子、半束での二次下界 | 退避 | shape: th:sh-lg, prop:sh-linear, prop:sh-binary |
| 局所群の座標による特徴付け（Straubingを使う改良証明も含む） | 退避 | shape: app:lg |
| NL完全性、対グラフ、短い証明書の詳細 | 退避 | comparison: lem:path, prop:graph, prop:certificates |
| 包含の片側上界と固定ランクでの判定時間の独立した系 | 退避（主定理の包含強制・学習計算量は保持） | comparison: cor:one |

## 再編成の方法

shape.tex（英日）を現行入力から外して退避した。cor:radixをdegree.texに移植し、degree.texを唯一の付録にする。比較・診断節の不要部分を取り除き、原始根の冪への正則言語包含で決定可能性を示す。導入・学習節の付録参照、文献、READMEを整合させる。主分類の数学的経路（特にcompletion、periodの証明）は変更しない。独自の新しい主張を追加しない。

## 復元手順（安全な別ブランチ）

完全版をそのまま読みたい場合は退避先のmain.pdf / japanese/main_JP.pdfを開く。TeXを組み直すなら同ディレクトリで latexmk -pdf main.tex、japanese/で latexmk -xelatex main_JP.tex。

完全版を現行ソースとして試したい場合は、現在の作業をコミットしてから**別ブランチ**を作り、基準コミットの原稿ファイルを復元する。以下はリポジトリ直下で実行する例（研究・Lean・履歴は巻き戻さない）。

```sh
git switch -c 13/restore-pre-bplus
d=13_arity-and-positive-evidence
git restore --source=d0a30335935fb22792d2d31acc7045c7c8cc0ceb -- "$d/main.tex" "$d/classification.tex" "$d/growth.tex" "$d/completion.tex" "$d/period.tex" "$d/obstruction.tex" "$d/learning.tex" "$d/comparison.tex" "$d/shape.tex" "$d/degree.tex" "$d/references.tex" "$d/japanese/main_JP.tex" "$d/japanese/classification.tex" "$d/japanese/growth.tex" "$d/japanese/completion.tex" "$d/japanese/period.tex" "$d/japanese/obstruction.tex" "$d/japanese/learning.tex" "$d/japanese/comparison.tex" "$d/japanese/shape.tex" "$d/japanese/degree.tex" "$d/japanese/references.tex" "$d/checks/replay.txt"
git diff
git add -- "$d"
git commit -m "Restore pre-B+ manuscript in a separate branch"
```

後から部分的に戻す場合は採否表のラベルと原本を参照し、重複する cor:radix、付録番号、参考文献、本文の参照、検査結果を調整する。現在のmainを強制的に巻き戻さない。上のコマンドは復元の例であり本作業で実行したものではない。

## 検証の範囲

B+英日TeXの展開による静的照合：ラベル77、文献キー17、独立行数式57。削除前は95、23、67。重複・未解決参照・未解決引用を検査する。既存有限計算の数値結果は保持し、checks/replay.txtの構造検査3行のみ更新。既存のLeanは基準423ea732に対応する歴史的検証資産であり、B+での対応確認や再形式化が完了したとはしない。最終ビルドは既存PDFワークフローで行う。本編集時の完全なLean再実行・独立査読・実測査読負担評価は未実施。

## 今後

退避した精密上界・代数的構造・判定計算量は将来の論文02再構成や博士論文で参照できる。独立投稿としての新規性・重複は別途確認する。Astra 6.3への課題はB+の核心証明（低ランク帰還・Crossing・Sites等）に集中する。