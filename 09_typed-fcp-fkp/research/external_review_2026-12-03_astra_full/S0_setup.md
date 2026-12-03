# S0_setup

固定版の英語 TeX・同版クラス・PDF を取得した。pdfinfo は A4・31頁。初回は pdflatex.fmt 欠落で失敗。ローカルで format、既設フォントの map と必要な PK を生成し、元の main.tex とクラスを変更せず pdfLaTeX を3回完走した。最終ログに undefined references、multiply defined labels、Overfull の該当なし。生成 PDF は31頁。配布 PDF 自体も取得時に31頁を確認した。

| 序論 | 本文根拠 |
|---|---|
| A | 3.5 → 4.1–4.4（型消去、削除、積、全長） |
| B(i)/(ii)/(iii) | 5.2 / 4.5 / 5.1(c) |
| C(i)/(ii)/(iii)/(iv) | 5.1(b)+5.2 / 4.5+5.4 / 6.3 / 6.7（j=1） |
| D | 6.10(a,b)、下界に6.9 |

| 番号 | 環境 | ラベル | 開始行 |
|---|---|---|---:|
| A | mainthm | — | 160 |
| B | mainthm | — | 178 |
| C | mainthm | — | 219 |
| D | mainthm | — | 253 |
| 2.1 | lemma | lem:clark | 377 |
| 2.2 | lemma | lem:reach | 407 |
| 2.3 | fact | fact:ky | 439 |
| 2.4 | definition | def:typed | 472 |
| 2.5 | lemma | lem:product | 481 |
| 2.6 | lemma | lem:nodes | 515 |
| 3.1 | lemma | lem:typed-galois | 542 |
| 3.2 | lemma | lem:star | 557 |
| 3.3 | definition | def:typed-props | 573 |
| 3.4 | definition | def:presentation | 587 |
| 3.5 | lemma | lem:reduction | 616 |
| 4.1 | lemma | lem:capture | 651 |
| 4.2 | lemma | lem:one-word | 672 |
| 4.3 | theorem | thm:general-lower | 691 |
| 4.4 | corollary | cor:capture-total | 722 |
| 4.5 | theorem | thm:deletion | 748 |
| 4.6 | proposition | prop:one-kernel | 761 |
| 4.7 | theorem | thm:principal | 788 |
| 4.8 | proposition | prop:nonprincipal | 830 |
| 5.1 | proposition | prop:deletion-upper | 911 |
| 5.2 | proposition | prop:untyped-frames | 980 |
| 5.3 | remark | rem:Hn-total | 1026 |
| 5.4 | remark | rem:Ln-sU | 1044 |
| 5.5 | proposition | prop:culminative | 1068 |
| 6.1 | proposition | prop:ideal | 1130 |
| 6.2 | remark | rem:ideal-examples | 1166 |
| 6.3 | proposition | prop:mark-total | 1182 |
| 6.4 | theorem | thm:general-gap | 1201 |
| 6.5 | lemma | lem:marked-node | 1231 |
| 6.6 | lemma | lem:mixing | 1253 |
| 6.7 | theorem | thm:frame-total | 1272 |
| 6.8 | example | ex:flat | 1343 |
| 6.9 | lemma | lem:capture-left | 1382 |
| 6.10 | theorem | thm:tagged | 1418 |
| 7.1 | proposition | prop:learners | 1510 |
| 7.2 | lemma | lem:rec-kernel | 1569 |
| 7.3 | corollary | cor:rec-data | 1594 |
| 7.4 | remark | rem:rec-data | 1616 |
| 7.5 | corollary | cor:primal-data | 1630 |
| 7.6 | proposition | prop:dual-refutation | 1657 |
| 8.1 | proposition | prop:duality | 1715 |
| 9.1 | openproblem | op:frame-exponent | 1772 |
| 9.2 | openproblem | op:reverse | 1783 |
| 9.3 | openproblem | op:further | 1794 |
