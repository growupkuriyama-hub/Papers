# 01 POS 論争の再構成と一次文献

検索日：2026-12-04（JST）。検索は Web 検索と公開 PDF の取得による。**本文を読めた範囲**を各項目に明記する。読めていない部分について内容を推測して書かない。

## 1. 読めた範囲の一覧

| 文献 | 読めた範囲 | 本研究で使う事実 |
|---|---|---|
| Legate & Yang 2002, *The Linguistic Review* 19:151–162 | PDF 本文（p.151–162）の数値部分を取得 | Nina（CHILDES、56 ファイル）：46,499 文、疑問文 20,651、決定的な型の極性疑問文 0、複雑主語の wh 疑問文 14（疑問文中 0.068%）。Adam：20,372 文、疑問文 8,889、極性 0、wh 4（0.045%）。比較基準 1.2%（p.156）。Pullum & Scholz の推定 0.1–1%（p.155）。**注意**：「40 倍低い」という本文の主張は自身の数値（1.2/0.068 ≈ 17.6）と合わない（取得ツールの検算、未独立確認）。 |
| Pullum & Scholz 2002, *TLR* 19:9–50 | 冒頭部と、Legate & Yang による要約 | WSJ の最初の 500 文中 5 文（1%）が決定的な型（L&Y p.154 経由） |
| Perfors, Tenenbaum & Regier 2011, *Cognition* 118:306–338 | PDF の前半約 100k 字（§1–§3.2、Table 2 まで） | Adam を 21,671 トークン／2,336 型に整理（§2.3）。型の事前確率は等しい（p.313）。トークン単位の尤度では線形（正則）文法が優位になり、型単位の評価を採った（p.320）。Level 6 で CFG-L −27,678 対 REG-M −27,779（Table 2）。疑問文は平叙文の変換ではなく CFG で直接生成（p.316）。 |
| Hsu & Chater 2010, *Cognitive Science* 34:972–1016 | abstract と導入部の断片 | MDL により「制限」を正例だけから学ぶのに必要なデータ量を見積もる枠組み |
| Hsu, Chater & Vitányi 2011, *Cognition* 120:380–390 | abstract | 生成モデルとしての学習で、正例のみから極限で生成モデルを学べる |
| Hsu, Horng, Griffiths & Chater 2017, *Cognitive Science* 41:1155–1167 | abstract | 「不在」が証拠になる強さは、その不在がどれほど予期されないかで決まる（ベイズ分析と実験） |
| Perfors, Tenenbaum & Wonnacott 2010, *J. Child Lang.* 37:607–642 | abstract | 動詞構文の階層ベイズ（overhypothesis）。動詞間のばらつきが一般化を左右 |
| Reali & Christiansen 2005, *Cognitive Science* | abstract・導入 | bigram/trigram 統計で文法的な複雑疑問文が選ばれる（間接統計証拠） |
| Kam, Stoyneshka, Tornyova, Fodor & Sakas 2005（拡張要旨） | 冒頭 | R&C の効果は関係代名詞と助動詞の表層の重なり（who's 等）に依存し、それを除くと弱まる |
| Clark & Eyraud 2007, *JMLR* 8:1725–1745 | abstract | 代入可能な CFL は正例から多項式同定可能。構成素ではなく統語合同の同定で十分 |
| Clark 2013, *JMLR* 14:3537–3559 | abstract | 代入可能性に基づく強学習（文法の同型まで） |
| Berwick, Pietroski, Yankama & Chomsky 2011, *Cognitive Science* 35:1207–1242 | abstract | POS の核心は構造依存の制約（形と意味の対応）であり、統計的再分析はそれに答えていないとの主張 |
| Yedetore, Linzen, Frank & McCoy 2023, ACL | abstract・序論 | CHILDES 規模で訓練した LSTM・Transformer は線形規則に近い汎化 |
| Ahuja et al. 2025, *TACL* 13:121–141 | abstract・序論 | 言語モデル目的で訓練した Transformer は階層的に汎化。ベイズ的な事後確率（単純さと適合度）で説明 |
| McCoy & Griffiths 2025, *Nature Communications* 16 | abstract | ベイズ的事前分布をメタ学習でニューラルネットに移す。2026 年の批判コメント（Well, Tarshish, Lan & Katzir, arXiv:2608.12974）あり |
| Diessel（関係節の獲得） | 抄録・断片 | 主節主語を修飾する関係節は子どもの発話で稀 |
| Ambridge et al. 2018（preemption と entrenchment のメタ分析）, Goldberg 2011 | abstract | 不在からの負の証拠（entrenchment）と競合形による先取（preemption） |

**読めなかった・未確認**：Crain & Nakayama 1987 の本文（誤りの種類と数）、Gold 1967・Angluin 1980 は既知の定理として扱い本文は再読していない。Lan–Chemla–Katzir、Wilcox–Futrell–Levy、Kallini et al. 2024、Lambert–Rawski–Heinz は今回本文に当たっていない（`[UNVERIFIED]` の扱い）。

## 2. 論争の整理表

| POS 主張の具体的な版 | 対立する説明 | 実際に観測された入力・行動 | 既存結果で解決済みの部分 | 未解決の数学的問い | 反証可能性 |
|---|---|---|---|---|---|
| P1：決定的な極性疑問文は**ゼロ**（L&Y） | 「ゼロではなく 0.1–1%」（P&S） | Nina・Adam で極性 0、複雑主語の wh 疑問 0.045–0.068%（L&Y） | 頻度の数え方の対立は経験的に整理済み | 「ゼロ」と「稀」の差が学習にどれだけ効くかの定量 | コーパスの再集計 |
| P2：証拠は**少なすぎる**（L&Y の 1.2% 基準） | 少なくても十分（P&S） | 同上 | 1.2% 基準は他のパラメータ設定からの類推で、理論的な導出は無い | 必要な直接証拠量の理論値 | 年齢別の獲得時期との照合 |
| P3：**間接**統計証拠で足りる（R&C、PTR） | 間接証拠は浅い手がかりに依存（Kam et al.）、問いを取り違えている（BPYC） | n-gram の効果は表層の重なりに依存 | — | 間接証拠は「証拠」として働き得るのか、事前分布として働くのか | 表層の重なりを除いた人工言語 |
| P4：学習者は線形規則を**仮説空間に持たない**（Crain & Nakayama） | 一般的な単純性バイアスで足りる（PTR、Ahuja） | 子どもは線形型の誤り（*Is the boy who smiling is happy?）をしない（C&N の主張、本文未確認） | 誘導産出の結果は再現性が議論されている（未確認） | 必要なバイアスの「量」 | 誤り率と事後確率の対応 |
| P5：有限データでは全規則を排除できない（Gold 型） | 確率的学習なら極限で可能（Hsu–Chater–Vitányi） | — | Gold の不可能性と確率的極限学習はともに既知 | 有限標本での量的な交換関係 | — |

区別の注意（依頼書 §3.2）：「証拠がゼロ」（P1）、「少ない」（P2）、「利用しない」（P4 の一部）、「規則が一意に決まらない」（識別不能性、本研究の命題 N）、「有限データでは排除できない」（P5）は別の主張である。本研究の定理は主に識別不能性（P3・P4）と「少ない」（P2）の定量化に関わる。

## 3. 旗艦にできる問いの候補と、既存結果で済むかの判断

| 問い | 既存の教科書的結果で終わるか |
|---|---|
| Q1：診断例のない入力から H と L を区別できるか | **ほぼ終わる**。分布が一致すれば区別できない（識別可能性の定義）。新しいのは「平叙文が補助統計量（ancillary）になる」という形で POS の具体的な版に当てはめることだけ。→ 命題 N、定理 C（技術的新規性は低い） |
| Q2：制限 C と一般化 H の選択で、不在の罰則と必要なバイアスはどれだけか | 部分的。Hsu & Chater の MDL 量の見積もり、Hsu et al. 2017 の不在推論、PTW 2010 の overhypothesis が近い。**用法の結合強度による罰則の形の変化（線形と対数）と、間接証拠が罰則を増やす向き**は、今回確認した範囲の文献には無かった（ただし網羅的ではない）。→ 定理 E |
| Q3：「構造依存性」の制約は H を選ぶのに十分か | 既存の議論（Clark & Eyraud の代入可能性、PTR の文法型比較）は十分性の方向。**線形規則が弱等価な別文法上の構造依存規則になる**という観察を明示した文献は今回の検索では見つけられなかったが、既知の可能性は高い。→ 命題 R |

## 4. 参考文献（今回確認した書誌）

- Legate, J. A., & Yang, C. D. (2002). Empirical re-assessment of stimulus poverty arguments. *The Linguistic Review*, 19, 151–162. doi:10.1515/tlir.19.1-2.151
- Pullum, G. K., & Scholz, B. C. (2002). Empirical assessment of stimulus poverty arguments. *The Linguistic Review*, 19, 9–50.
- Perfors, A., Tenenbaum, J. B., & Regier, T. (2011). The learnability of abstract syntactic principles. *Cognition*, 118, 306–338. doi:10.1016/j.cognition.2010.11.001
- Perfors, A., Tenenbaum, J. B., & Wonnacott, E. (2010). Variability, negative evidence, and the acquisition of verb argument constructions. *Journal of Child Language*, 37(3), 607–642. doi:10.1017/S0305000910000012
- Hsu, A. S., & Chater, N. (2010). The logical problem of language acquisition: A probabilistic perspective. *Cognitive Science*, 34(6), 972–1016. doi:10.1111/j.1551-6709.2010.01117.x
- Hsu, A. S., Chater, N., & Vitányi, P. M. B. (2011). The probabilistic analysis of language acquisition. *Cognition*, 120, 380–390. doi:10.1016/j.cognition.2011.02.013
- Hsu, A. S., Horng, A., Griffiths, T. L., & Chater, N. (2017). When absence of evidence is evidence of absence. *Cognitive Science*, 41(S5), 1155–1167. doi:10.1111/cogs.12356
- Reali, F., & Christiansen, M. H. (2005). Uncovering the richness of the stimulus. *Cognitive Science*, 29, 1007–1028.
- Kam, X.-N. C., Stoyneshka, I., Tornyova, L., Fodor, J. D., & Sakas, W. G. (2005/2008). Bigrams and the richness of the stimulus.（拡張要旨のみ確認。2008 年 *Cognitive Science* 版の書誌は未確認）
- Clark, A., & Eyraud, R. (2007). Polynomial identification in the limit of substitutable context-free languages. *JMLR*, 8, 1725–1745.
- Clark, A. (2013). Learning trees from strings. *JMLR*, 14, 3537–3559.
- Berwick, R. C., Pietroski, P., Yankama, B., & Chomsky, N. (2011). Poverty of the stimulus revisited. *Cognitive Science*, 35(7), 1207–1242. doi:10.1111/j.1551-6709.2011.01189.x
- Yedetore, A., Linzen, T., Frank, R., & McCoy, R. T. (2023). How poor is the stimulus? *ACL 2023*, 9370–9393. doi:10.18653/v1/2023.acl-long.521
- Ahuja, K., et al. (2025). Learning syntax without planting trees. *TACL*, 13, 121–141. doi:10.1162/tacl_a_00733
- McCoy, R. T., & Griffiths, T. L. (2025). Modeling rapid language learning by distilling Bayesian priors into artificial neural networks. *Nature Communications*, 16. doi:10.1038/s41467-025-59957-y
- Crain, S., & Nakayama, M. (1987). Structure dependence in grammar formation. *Language*, 63, 522–543.（本文未確認）
- Gold, E. M. (1967). Language identification in the limit. *Information and Control*, 10, 447–474.（既知）
- Le Cam の二点法、全変動距離の積の扱い（教科書的事実、Tsybakov 2009, *Introduction to Nonparametric Estimation*, Ch. 2）
