# 論文09：量的分布学習版の和訳（作業中）

底本は [main統合時の英語原稿（30ページ）](https://github.com/growupkuriyama-hub/Papers/blob/9789d5aae6aaa09c1c43f89125c79817846c6d13/09_typed-fcp-fkp/main.tex)。英語版と旧IJFCS日本語版は変更しない。ここは翻訳作業用であり、投稿用・完成版ではない。

- 済：題名、要旨、キーワード、第1節（序論、比較表）、第2節（モデルと証拠、更新の遅れの反例）。
- 次：第3節「露出・反証・頑健な証拠」。協調反証から到達可能な反例履歴へ進み、その後で第4節の計算量結果を訳す。
- [6ページの作業稿 PDF](main_JP.pdf)。第3節以降は未訳。
- ビルド：Noto Serif CJK JP を使い、`latexmk -xelatex main_JP.tex`。
- 主要語：robust evidence＝頑健な証拠、Dual learner＝双対学習器、membership query＝所属質問、context width＝文脈幅、reset marker＝リセット標識。固定アルファベットの単位重み結果と、増大する添字付きアルファベットの重み付き結果は区別する。
