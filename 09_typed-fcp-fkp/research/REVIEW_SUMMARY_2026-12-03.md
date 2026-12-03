# 2026-12-03 の全体査読のまとめ（Astra S0–S7 ＋ ChatGPT による S8・S9 と検証）

- 対象：`main` の commit `265762a` の `main.tex`（31 頁）
- Astra：依頼文 [`PROMPT_review_astra_2026-12-03.md`](PROMPT_review_astra_2026-12-03.md)。S0〜S7 を終えた後、S8 の前で停止（Astra は以後使えない）。記録は [`external_review_2026-12-03_astra_full/`](external_review_2026-12-03_astra_full/)（ブランチ `09/astra-review-2026-12-03` の `81a16f8` から取り込み）。指摘は Q01〜Q14。
- ChatGPT：依頼文 [`PROMPT_review_chatgpt_2026-12-03.md`](PROMPT_review_chatgpt_2026-12-03.md)。次の三つを行った。
  - S8・S9 を独立に判定した。
  - Q01〜Q14 を検証した。
  - 新しい指摘 G01〜G09 を出した。

  原本は [`external_review_2026-12-03_chatgpt_finish/`](external_review_2026-12-03_chatgpt_finish/)。

## 総合判定

- **ChatGPT：Major Revision、76/100**（暫定 78 から、Q08 を独立に反証したため正しさを 2 点減）。内訳は次のとおり。
  - 正しさ 14
  - 新規性 16
  - 重要性 15
  - 書き方 13
  - IJFCS 適合 18
- Reject にしない理由（ChatGPT）は、反証されたのが補助的な学習の節（Algorithm 3 の段落）の演算の仮定だけで、A〜D と逆向きの中心の数学には及ばないこと。
- Major にする理由は、外部定理の適用の誤りと形式化の申告の強すぎが、英語の校正では済まないこと。
- **新しい結果に誤りは見つかっていない。** 定理 4.7、命題 4.8、補題 6.9、定理 6.10、Theorem D は両者とも正しいと判定し、反例もない。

## Q01〜Q14 への ChatGPT の判定：14 件すべて同意

| id | 分類 | 行 | 内容 |
|---|---|---|---|
| Q08 | FALSE | 1695–1705 | 演算 $\cap$ だけの Algorithm 3 では、短い初期語で $H_n$ を表せない（$n=20$ で定理 6.7 と矛盾、ChatGPT が独立に計算）。安定時の下界と、拡張正則演算 $\{\cap,\mathrm{compl},\emptyset,\mathrm{concat},\{\langle\}\}$ を要する短い初期語の主張を分ける |
| Q09 | GAP | 1697–1705 | 正規化された atom の短い初期語（二つの順序の場合、$|b_n|=(n+1)^2$）、「因子として」、追加集合 $D'\cup\{t\}\cup D''$ の量化。ChatGPT が $n\le4$ で列挙して確認 |
| Q12 | OVERCLAIM | 99, 335–345, 1845–1855 | 「All results except a cited fact are formalized」は強すぎる。次の 3 点が形式化されていない：命題 4.8(a)(c) の非終端記号の数（目視）、定理 6.10(a) の上界に等号で達すること、Algorithm 3 の外部定理。ChatGPT の推奨は「表現を弱める」 |
| Q13 | OVERCLAIM | 1809–1814 | 結論で定理 6.4 の仮定（強制する文脈、初期記号）を省いている |
| Q14 | OVERCLAIM | 1826–1832 | 「標識 2 個以上を残す」族 $L'_n$ にも捕獲条件 (4.1) が成り立ち、$n\ge3$ で核の下界 $3\cdot2^n-n-10$ が得られる。ChatGPT が独立に証明し、$n=2,3,4$ で例外がちょうど 1 個であることを確認。命題として 6.2 の直後に入れる案と英文案あり |
| Q05 | GAP | 1784–1791 | 未解決問題 9.2 の十分条件を、最適な核の積 $P^*$ と一様な多項式 $p$ で定式化する |
| Q07 | GAP | 170–179 | 特殊化に $n\ge2$ |
| Q01–Q04, Q06, Q10 | MINOR | — | 表現と範囲の明記（Q03：命題 4.6 を定理 4.7 の系に） |
| Q11 | MISSING-REF | 1253–1270 | Ogden–Ross–Winklmann (1985) の interchange lemma（実在は両者が確認） |

## ChatGPT の新しい指摘 G01〜G09

| id | 分類 | 行 | 内容 |
|---|---|---|---|
| G01 | MINOR | 105–284, 1471–1484 | 序論の主定理を三群（一般の下界 A、分離 B〜D、逆向き 4.7/4.8）に。表に $M^\sharp_n$（D）を入れ、上界と下界、積と全長を別の列に |
| G02 | MINOR | 709–719 ほか | 境界をまたぐ鎖の議論を共通の補題と図に |
| G03 | MINOR | 830–902 ほか | $V_n$ の 4 族、mixing の符号、学習器の更新を図表に |
| G04 | MINOR | 192–205 ほか | 英語表現 4 箇所 |
| G05 | OVERCLAIM | 89–91 | Abstract の「untyped context presentations have product size polynomial」を「admit … of polynomial product size」に |
| G06 | MINOR | 839–851, 335–345 | 命題 4.8 の $\rho=2$、$\kappa=2$ も Lean では上界だけ（Q12 に付随） |
| G07 | MINOR | 1336–1341, 1695–1705 | Q08 の障害は Boolean 演算だけの場合にも及ぶ |
| G08 | MINOR | 126–129 ほか | 固定の $r,k$ と学習器の成功の関係を序論で明確に |
| G09 | MINOR | 1064–1066, 1828–1832 | 「The existence of the deleted word matters」は誤解を招く（Q14 とあわせて） |

## 長さ（S8）

31 頁は不採択の理由にはならないが、本文 24〜27 頁程度を編集の目標として提案している（誌の上限ではない）。主な提案は次のとおり。

- 序論を 254 行から 140〜170 行に縮める。
- 命題 4.6 を系にする。
- 命題 4.8 の閉包の全照合、命題 5.5 の構成、例 6.8 を付録に回す。
- 結論を半分にする。

## 投稿前に必ず直す 10 件（ChatGPT の順）

1. Q08
2. Q09
3. Q12（G06 を含む）
4. Q13
5. Q14（G09 を含む）
6. Q05
7. Q04
8. Q07
9. Q01・Q02（G05 を含む）
10. G01・Q03・Q10・Q11
