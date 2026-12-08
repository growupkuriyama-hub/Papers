# 10 — The Quantitative Complexity of Learning Type-Distinguishable Tree Languages

**TCS向け改稿。著者確認前であり、未投稿。**

- 英語版：[TeX](main.tex) · [PDF・22ページ](main.pdf)
- 日本語版：[TeX](japanese/main_JP.tex) · [PDF・22ページ](japanese/main_JP.pdf)。改稿後の本文全体に対応。日英で共通の参照ラベルを保持。旧稿の個別構成・探索付録までは翻訳していない。
- [改稿前の保存版・削除箇所の索引・復元手順](archive/pre-tcs/README.md) · [進捗と履歴](PROGRESS.md) · [研究計画](RESEARCH_PLAN.md)

[2026-12-06の査読対応表と旧版へのリンク](reviews/RESPONSE_2026-12-06_R1R2-style.md)

## 論文の中心

展開木のノード数で、型別代表木・特徴標本・ロッキング列のサイズを区別する。線形群・逐次アーベル層・消約層の多項式上界、相対的な連言文脈による学習者選択に依らない下界、全射な2元観測器および全定数付き半群の完全分類を本文に残した。非全射な場合に台集合上で非アフィンであっても、像が1元なら下界は従わない。指数下界は例数や時間、DAG圧縮サイズに対するものではない。

個別の AND 構成や可換冪等の場合の探索、旧稿の詳細な実験記録は旧版と研究ディレクトリに保存。3元19,683表の独立な文脈検算は [スクリプト](research/tcs-edit/paper10_verify_context_counts.js) と [ログ](research/tcs-edit/context-counts.log) を参照。

ビルド：英語版はルートで `latexmk -pdf main.tex`、日本語版は `japanese/` で Noto Serif CJK JP を使い `latexmk -xelatex main_JP.tex`。

投稿前の追補：[3元分類の再現手順・全演算表の証明書](research/three-element-certificates/README.md)。現行稿の関連研究・下界の適用範囲も日英両版で照合。AI利用開示は著者確認待ちの草稿です。
