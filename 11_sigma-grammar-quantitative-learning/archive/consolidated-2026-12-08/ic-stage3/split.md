# 論文11：TCS版と I&C 版の切り分け案

**推奨：TCS版を先に出すなら、構文ラベル付き対グラフ（現行
Prop. 4.5）と、それを使うランク0の非LG多項式上界（現行
Thm. 6.1）はTCSの投稿原稿から外し、I&Cに残す。**
この判断は、I&Cを「アフィンしか扱えない論文」とするという
意味ではない。巡回側の上界は2状態全体に適用される。部分木DAGまで含む完全な境界はアフィンで確定している。
展開サイズについては最大終端アリティ2以下、または両値が葉で
名付けられた固定署名にまで広がった（EXPANDED_FRONTIER.md）。

## 収録範囲

| 原稿 | 主成果として置く | 重ねて主張しない |
|---|---|---|
| TCS | 半群保存拡張でのLG境界、最小二状態分岐シグネチャでの境界、部分木DAG下界。元の**作用**でラベル付けする対グラフ、展開入力の多項式時間更新、既存の個別RTG比較は維持。 | 構文ラベル付き対グラフと、それに基づく一般のランク0非LG上界。各種観測器の巡回性とランク1の分類も収録しない。 |
| I&C | **構文**でラベル付けする対グラフ、ランク0の非LG上界、ランク1での巡回側上界。展開サイズでの新しい非アフィンを含む境界と、アフィンのDAG強化を区別して主結果とする。 | TCSが先行した場合、そのLG境界と最小シグネチャ下界は既知の基礎として引用し、再度の主成果としない。 |

現行 main には両結果がすでに含まれる。下記は、そこから
投稿用の候補を作るための可逆パッチであり、履歴を消したり、
すでに公開された情報を非公開に戻したりする操作ではない。
投稿時には、該当する版の公開状況と関連原稿を、必要に応じて
編集部へ区別して説明する。今回の作業では投稿、外部連絡、
main の変更を行っていない。

## パッチ・復元・組版

- ベース：main のコミット
  d55049a1ded92a683a895a1f25d3bac31e2f22ae。英語TeXの blob は
  0456b8d7364ee18cb947b42425c62526a34d5c7e。
- [tcs_split.patch](tcs_split.patch) は日英の本文・要旨・結論の
  対象2結果と参照を除外し、翻訳のハッシュを更新する。計8テキスト
  ファイル。証明・旧版・研究履歴を削除せず、PDFバイナリは含まない。
- 著者が分離を選ぶ場合、基準コミットから投稿用ブランチを切った
  クリーンなチェックアウトで以下を実行する。以後 main が動いた
  場合には、同じ削除対象かどうかを先に差分で確認する。

~~~sh
git apply --check /path/to/tcs_split.patch
git apply /path/to/tcs_split.patch
cd 11_sigma-grammar-quantitative-learning
python3 -IWerror japanese/check_alignment.py
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
cd japanese
latexmk -xelatex -interaction=nonstopmode -halt-on-error main_JP.tex
~~~

元へ戻す場合は、変更されていない適用済みの投稿候補に対して
git apply -R --check、続いて git apply -R。PDFも投稿候補ごとに
再生成する。順適用、逆適用、日英対応をいずれも検証した。

- 日英対応：45ラベル、19文献項目、68参照、20の独立数式。
- 実ビルド：英文28頁、和文26頁。最終TeXログで参照未解決、引用未解決、
  文字欠落、はみ出しなし。和文PDF変換時に環境固有の
  dvipdfmx.cfg の探索警告のみ（フォントマップは明示指定し、変換成功）。
- 残る主要ラベル：prop:pair-graph、prop:poly-updates、
  thm:minimal-boundary、cor:rtg-affine。除外した
  prop:syntax-pairs、thm:unbranched-zero の参照はない。
