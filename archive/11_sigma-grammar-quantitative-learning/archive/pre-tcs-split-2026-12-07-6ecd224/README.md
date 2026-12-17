# 論文11：TCS / I&C 分離直前の完全保存版

基準は [main のコミット 6ecd224](https://github.com/growupkuriyama-hub/Papers/commit/6ecd224ce955b9f72b186b6d22ea225f55281ebb)。
`snapshot/` に当時の日英 TeX 全体、和文の分割ソースと整合チェッカー、日英 PDF をバイト単位で保存した。

| TCS 本文から外したもの | 退避場所（旧番号） |
|---|---|
| 構文ラベル付き対グラフによる巡回性の判定と証明 | [英語 §4.2](snapshot/main.tex)、[日本語 §§4–5 分割ソース](snapshot/japanese/sections/04-05-observers-extensions.tex) の `prop:syntax-pairs` |
| 階数0で LG を越える多項式上界と証明 | [英語 §6.1](snapshot/main.tex)、[日本語 §6](snapshot/japanese/sections/06-rank-zero.tex) の `thm:unbranched-zero` |
| それらを述べていた要旨・序論・結論の文言 | 同じスナップショットの日英全文 |

写像ラベル付き対グラフによる **LG の判定**、展開入力での多項式時間更新、既存の固定署名での下界と RTG との比較は TCS 版に残した。
アフィンの場合を含む第3段階の研究は [研究チェックポイント](https://github.com/growupkuriyama-hub/Papers/tree/5748488f063588ebfc78cec1b412d1927662f0c4/11_sigma-grammar-quantitative-learning/research/ic-restructure/stage3) に保存し、TCS 版には取り込まない。

## 検証と復元

このディレクトリで `(cd snapshot && sha256sum -c ../SHA256SUMS)` を実行すると保存版を検証できる。PDF は当時の GitHub 版であり、現在の投稿用 PDF ではない。

旧版全体を読むだけなら基準コミットを開く。復元して編集する場合は、クリーンな作業ツリーで **新しい研究ブランチ**を作り、リポジトリのルートから次を実行する。日英の作業中ファイルを上書きするため、main では実行しない。

```sh
p=11_sigma-grammar-quantitative-learning
cp -a "$p/archive/pre-tcs-split-2026-12-07-6ecd224/snapshot/." "$p/"
python3 -IWerror "$p/japanese/check_alignment.py"
```

2結果だけを新しい原稿に戻す場合は、表の各ラベルから証明を抜き出し、要旨・参照・定理番号を再調整する。退避は Git 履歴を書き換えず、過去版のアクセス権を変更しない。
