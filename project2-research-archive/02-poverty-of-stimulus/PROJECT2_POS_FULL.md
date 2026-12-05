# PROJECT2_POS_FULL — 刺激の貧困：英語の助動詞前置における「二つの問題」の数学

*The Poverty of the Stimulus: A Mathematical Theory — Run 1 (2026-12-04)*

ラベル：[KNOWN] [COROLLARY] [PROVED IN THIS RUN] [CONDITIONAL] [CONJECTURE] [COUNTEREXAMPLE] [EXPERIMENT ONLY] [FAILED ROUTE] [UNVERIFIED]。本報告の点検は同一セッション内の自己点検であり、独立査読ではない。

---

## 1. 取り組んだ問題（1 文）

英語の極性疑問文の助動詞前置について、複雑主語の疑問文という直接の診断例がほとんど無い入力から、学習者が (I) 主節の助動詞を前置する規則 H を最初の助動詞を前置する規則 L より選び、(II) 複雑主語の疑問文を禁ずる制限 C ではなく一般化 H を選ぶために、間接証拠（平叙文）と事前バイアスがそれぞれどれだけ寄与し得るかを、学習器非依存の下界と学習器族ごとの閉じた式で決めた。

## 2. 最も近い先行研究と読めた範囲

詳細は付録 01。本文まで読めたのは Legate & Yang 2002（頻度）と Perfors–Tenenbaum–Regier 2011（前半、Table 2 まで）。他は abstract・序論まで。

| 既に解決済み（と判断したもの） | 出典 |
|---|---|
| 決定的な型の極性疑問文は Nina・Adam で 0、複雑主語の wh 疑問文は疑問文の 0.045–0.068% | Legate & Yang 2002 |
| 階層的 CFG は単純さと適合度の釣り合いで正則文法に勝つ（型単位の尤度。トークン単位では正則文法が勝つ） | Perfors et al. 2011 |
| 代入可能な CFL は正例から同定でき、助動詞前置の正しい形を生成する | Clark & Eyraud 2007 |
| 正例のみから「制限」を学ぶデータ量の MDL 見積もり | Hsu & Chater 2010 |
| 不在は、予期される程度に応じて証拠になる | Hsu et al. 2017 |
| 文字列の統計からの議論は、形と意味の対応という本来の問題に答えていない | Berwick et al. 2011（主張） |
| CHILDES 規模の LSTM・Transformer は線形規則に近く汎化、言語モデル目的の Transformer は階層的に汎化 | Yedetore et al. 2023; Ahuja et al. 2025 |

## 3. 採用モデル

玩具族 𝔉：G1（S → NP Aux VP; NP → D N | D N RC; RC → who Aux VP; VP → V | V P NP）。変換 τ_H（S 直下の Aux を前置）と τ_L（最初の Aux を前置）。主語が単純な導出 T_s では一致、複雑な T_c では異なる（事実 F1・F2）。

| 要素 | 内容 |
|---|---|
| 観測 | 平叙文の文字列 m_D 個と、単純主語の疑問文の文字列 m_Q 個（対にしない、構造ラベル無し） |
| 潜在構造 | 導出木（F1 により文字列から一意に決まる） |
| 競合仮説 | H, L, C（記述量は定数差） |
| 帰納バイアス | 事前オッズ π_H : π_L : π_C と、用法パラメータの事前分布（非結合 U・結合 T・中心化 K） |
| 学習目標 | 診断領域（複雑主語の疑問文）での振る舞い ∈ {H, L, C} |
| データ分布 | 世界 w = (Ψ, θ_D, θ_Q)。平叙文・疑問文とも i.i.d.、主語の複雑さの率 θ_D, θ_Q |

## 4. 最も強い定理（証明全文は付録 05–07）

### 4.1 学習器非依存：保存則 [PROVED IN THIS RUN]

**Theorem C.** For every (possibly randomized) learner f and every m_D, m_Q,
  P_{w_H}(f = H) + P_{w_L}(f = L) + P_{w_C}(f = C) ≤ 1 + 2(1 − (1−ρ)^{m_Q}),
with equality for "answer C unless a complex question was seen, else the seen form". Also P_{w_H}(f ≠ H) + P_{w_C}(f ≠ C) ≥ (1−ρ)^{m_Q}.

前提となる **Proposition N**：平叙文は三つの世界で同分布（補助統計量）で、単純主語の疑問文だけのデータは H と L の世界で確率が等しい。よって平叙文はどれだけあっても H, L, C を区別しない。

### 4.2 学習器族ごと：交換法則 [PROVED IN THIS RUN]

**Theorem E.** If under H the predictive law of θ_Q given the declaratives is Beta(A, B), then for data without complex questions,
  ln[P(Z|C)/P(Z|H)] = Φ_{A,B}(m_Q) = Σ_{j<m_Q} ln(1 + A/(B+j)),  A·ln(1 + m/(A+B)) ≤ Φ ≤ A·ln(1 + (m−1)/B) + A/B,
with (A,B) = (α, β) (untied), (α + k_D, β + m_D − k_D) (tied), (κρ̂_D, κ(1−ρ̂_D)) (centred, plug-in).

**Corollary E5（直観に反する向き）.** For the tied learner, one more complex-subject declarative raises the absence penalty by exactly ln(1 + m_Q/(A+B)) nats.

**Corollary E2.** The MAP learner is misled (concludes the restriction before its first direct example) with probability exactly (1−ρ)^{m*(b)}, m*(b) = min{m : Φ(m) > b}; the exact critical bias is b*(δ) = Φ_{A,B}(n_δ − 1) with n_δ = ⌈ln(1/δ)/(−ln(1−ρ))⌉, and A·ln(1 + (n_δ−1)/(A+B)) ≤ b*(δ) ≤ A·ln(1 + (n_δ−2)/B) + A/B. By (C2), the MAP learner lies on the learner-independent frontier.

### 4.3 構造相対性 [PROVED IN THIS RUN]

**Proposition R.** The grammar G2′ (G1's NP/RC/VP rules plus S → D N Aux VP | D N who Aux Yc, Yc → VP Aux VP) is weakly equivalent to G1 with a yield-preserving bijection of derivations (same PCFG string distributions), and "front the S-daughter Aux" over G2′ is exactly τ_L.

### 4.4 反例・失敗ルート（付録 09）

FR1「非結合型は頑健」は Monte Carlo で反例（序盤は非結合型のほうが早く誤導される）。FR2「記述長の差は Θ(n)」は本族では定数（2 規則・9 記号）。FR3「構造依存バイアスで十分」は命題 R で反例。FR4「H は有限状態で書けない」は本族では誤り。FR5 学習器非依存の T1 は命題 N により不可能。

## 5. T1 / T2 / T3 の達成状況

| 課題 | 状況 | 未証明の最小補題 |
|---|---|---|
| T1 間接証拠の十分性 | 学習器非依存の版は**不可能を証明**（命題 N）。学習器を固定した版は系 E2 の十分条件で達成。間接証拠の尤度上の役割は「台の形成」（補題 S）だけで、H/L には 0、H/C には（結合型で）負 | — |
| T2 帰納バイアスの必要性 | 定理 C（等号つき）と命題 R で達成。ただし技術は Le Cam の二点法 | L1：主語内構造の種類 n に対する最小 CFG の差の下界 |
| T3 交換法則 | H/C について達成（定理 E、系 E1–E5、上界と下界が一致）。H/L には交換法則が存在しない（データの価値 0） | L2：中心化モデルの θ_D 積分版 |

## 6. 言語現象について言えること・言えないこと

言えること：
- 平叙文の豊かさは、主節助動詞か最初の助動詞かという選択には、尤度の意味で**全く**効かない（命題 N）。効くのは学習器の事前分布だけで、その中身は「構造依存性」一般ではなく構成素構造の選択（命題 R）。
- 一般化するか制限するかには、不在が証拠として効き、その強さは m_Q、ρ_D、ρ_Q、結合強度で決まる。用法を構文間で結合する学習器では、複雑主語の平叙文が多いほど一般化しにくい。
- 必要なバイアスの目安（ρ_Q = 5×10⁻⁴、δ = 0.05、仮定値）：非結合で約 8.7 nat（12.6 bit）。結合型で ρ_D/ρ_Q = 1, 4, 20 のときそれぞれ約 3, 12, 59 nat。

言えないこと：
- バイアスが言語固有の生得知識か、一般認知か、発達の中で学んだものか。
- 意味つき入力（Berwick et al. の形と意味の対応）での結論。
- 玩具族の外（目的語関係節、wh 疑問文、縮約、曖昧な文法）への一般化。

反証可能な予測（付録 08 §4）：
- E1：成人の人工言語学習で ρ_D を上げると、複雑主語の疑問文への汎化率は、結合型なら**下がる**、非結合型なら変わらない、硬い制約なら変わらない。
- E2：H 形と L 形の比は ρ_D, m_Q に依存しない（合理的学習者）。依存すれば、その学習者は表層の手がかりで形を選んでいる。

## 7. 採点・独立性・判定（付録 11）

| 採点 | 点 |
|---|---:|
| 現時点の証明済み成果のみ | 47 |
| 最有望の未解決命題 P★ が成立し、実験が予測を支持した場合（条件付き） | 64 |
| 研究継続の妥当性 | 50 |

TCS #1 とは完全に独立（その定理を使っていない）。判定：**方向転換**（旗艦定理の追求をやめ、理論＋事前登録実験の短報と、形式言語の小論文 P★ に分ける）。

## 8. 次に研究する場合のただ一つの命題：P★

主語内で助動詞を宿す修飾構造が n 種類ある族 G_n（R → r_i Aux v_i）で、
  min{|G| : L(G) = D_n ∪ Q_{L,n}} − min{|G| : L(G) = D_n ∪ Q_{H,n}} = Θ(n)。
上界 2n + O(1) は明示的。下界が本体。第一手は n ≤ 3 での最小文法の全探索。成立すれば、間接証拠（平叙文から学んだ主語内構造の豊かさ）が**事前分布を通じて**線形規則を高くつかせる仕組みに、非循環的な定理を与える。反証条件は o(n) の共有で D_n ∪ Q_{L,n} を正確に生成する文法の構成。定義・根拠は付録 11 §6。

## 9. 著者が自分で読むべきもの

1. 定理 C と Lemma TV（付録 06 §1）。2. 定理 E と系 E5（付録 07 §1–2）。3. Perfors et al. 2011 §2–3・Table 2・p.320。4. Hsu & Chater 2010（定理 E との重複確認）。5. Clark & Eyraud 2007（命題 R(d) の既知性）。

## 10. 保存先・SHA・再現・限界・次回の依頼文

- **リモート保存：できていない。** このセッションでは GitHub への push 権限が得られなかった（`add_repo(push)` が拒否、読み取りのみ許可）。push に成功したとは主張しない。
- ローカルブランチ `project2/poverty-of-stimulus-research`（`main` 04b687c から分岐）。最終 SHA は会話の報告に記載。git bundle と ZIP を会話に送付。claude.ai の Project「TCS」に `claude/project2-pos/PROJECT2_POS_FULL.md` として保存。
- 再現：`cd research/project2-poverty-of-stimulus/code && for f in conservation_check exchange_law critical_bias_table toy_grammars; do python3 -I $f.py; done`（標準ライブラリのみ、seed 20261204）。
- 未取得資料：CHILDES 本体（ρ_D, ρ_Q の実測）、Crain & Nakayama 1987 本文、Hsu & Chater 2010 本文、Berwick et al. 2011 本文、Lan–Chemla–Katzir、Wilcox–Futrell–Levy、Kallini et al. 2024。
- 自己点検の限界：同一セッションの自己点検。文献の網羅性は abstract 水準。F1・F2 の一般深さの証明は概略。

### 次回の依頼文

```
Project #2 第2回（POS）：命題 P★ と実測

前提：ブランチ project2/poverty-of-stimulus-research（著者が bundle から push 済みのもの）を再開する。
main と既存論文は変更しない。補題・反例ごとに commit/push し、リモート SHA で確認する。
ラベル：[KNOWN] [PROVED IN THIS RUN] [CONDITIONAL] [CONJECTURE] [COUNTEREXAMPLE] [EXPERIMENT ONLY] [FAILED ROUTE] [UNVERIFIED]。

1. 命題 P★：G_n（S → NP Aux V; NP → D N | D N R; R → r_i Aux v_i, i=1..n）について、
   D_n ∪ Q_L,n と D_n ∪ Q_H,n の最小 CFG（右辺長の総和）の差が Θ(n) か。
   (a) n ≤ 3 で最小文法を全探索する検査器（右辺長と非終端記号数に上限）を書き、差を表にする。
   (b) 下界の証明を目指す。反例（o(n) の共有で正確に生成する文法）が出たら最小のものを報告。
   (c) 再帰（VP → V P NP）を戻した族と、目的語関係節を加えた族で同じ問いを検査する。
2. 文献：Hsu & Chater 2010、Perfors et al. 2010、Goldberg 2011、Ambridge et al. 2018 の本文を読み、
   系 E5（複雑平叙文が不在の罰則を増やす向き）が既に述べられていないか確認する。
3. CHILDES（Brown, Suppes, Manchester）で ρ_D（平叙文の主節主語が助動詞を含む率）と ρ_Q（極性疑問文）、
   m_Q を実測できるか調べる。取得できなければ、手順だけを確定させる。件数を推測しない。
4. 人工言語実験 E1・E2 の事前登録案（刺激リスト、検出力計算、分析計画）を作る。
5. 採点（前回 47/64/50 と比較）と GO / 条件付き GO / 方向転換 / NO-GO。
```

---

# 付録（個別記録 00–11 の全文）

---

<!-- appendix: 00_PROGRESS.md -->
## 00 PROGRESS — Project #2：刺激の貧困（POS）の数学的理論

### 状態（2026-12-04 07:10–JST 開始）

| 項目 | 値 |
|---|---|
| 参照元 | `growupkuriyama-hub/papers` の `main` HEAD `04b687c40cabd6afaed7520426af65a8aa0ff37d`（2026-12-03 13:31 UTC） |
| 作業ブランチ | `project2/poverty-of-stimulus-research`（**ローカルのみ**） |
| 保存ディレクトリ | `research/project2-poverty-of-stimulus/` |
| 既存の同名ブランチ | リモートに無し（`git ls-remote` で確認、2026-12-03 22:14 UTC） |
| 参照した過去ブランチ | `project2/claude-strategy-review`（f161d5f）、`project2/hierarchical-observation-research`（3c2dc27） |

### 保存状況（重要）

- **GitHub への push はできていない。** このセッションでは `add_repo(access: push)` が権限分類器により拒否され、読み取り（匿名 clone）のみが許可された。push に成功したとは主張しない。
- 代替保存：(1) ローカルのブランチに小さな単位で commit（SHA は本ファイル末尾の表に記録）、(2) claude.ai の Project「TCS」に `claude/project2-pos/` として節目で保存、(3) 最終成果物をファイルとして会話に送付。
- 著者が push する場合の手順：送付した `project2-pos-research.bundle`（git bundle）または ZIP を取り込み、`git push origin project2/poverty-of-stimulus-research`。

### 取得できた資料

- 一次文献（本文を読めた範囲）：Legate & Yang 2002（頻度の数値、p.154–158）、Perfors–Tenenbaum–Regier 2011（§2.3, Table 2, p.313–321 の前半 100k 文字）、Hsu & Chater 2010（abstract と要旨）、Ahuja et al. 2025 TACL（abstract・序論）、Yedetore et al. 2023（abstract・序論）、Clark & Eyraud 2007（abstract）、Berwick et al. 2011（abstract）、Hsu et al. 2017（abstract）。詳細は `01_POS_PROBLEM_AND_LITERATURE.md`。
- CHILDES 本体：**未取得**（ネットワーク許可外）。コーパス頻度は既存論文の報告値のみを引用。

### 探索の結果（要約）

- 旗艦の答え（限定版）：英語の助動詞前置について、POS は数学的に二つの独立な問題に分解される。
  - (I) 形の選択（主節助動詞 H か最初の助動詞 L か）：診断例のない入力は、平叙文をいくら含んでも H と L を全く区別しない（命題 N、定理 C）。必要な事前制約は「タイブレーク」だけだが、それは消去できない。しかも L は弱等価な別文法上の構造依存規則なので（命題 R）、制約の中身は「構造依存性」一般ではなく構成素の選択である。
  - (II) 一般化の有無（H か、複雑主語の疑問文を禁ずる制限 C か）：診断例の不在は証拠になり、その強さは閉じた式 Φ(m) = Σ_{j<m} log(1 + A/(B+j)) で決まる（定理 E）。必要な事前バイアスは b* ≈ A·ln(1 + ln(1/δ)/(K ρ_Q))。用法を構文間で結合する学習器では、間接証拠（複雑主語の平叙文）が増えるほど不在の罰則が増える。
- 判定：**方向転換**（数理言語学の旗艦としてではなく、認知科学向けの「理論＋事前登録実験」論文として条件付きで継続）。点数は `11_SCORING_AND_DECISION.md`。

### 次にすべき最小の作業

1. 著者が push 権限のある環境で bundle を取り込み、リモートの SHA を確認する。
2. CHILDES（Brown: Adam, Eve, Sarah; Suppes: Nina）で、平叙文の複雑主語率 ρ_D と極性疑問文の複雑主語率 ρ_Q を実測する（`08_EMPIRICAL_BRIDGE.md` §3 の手順）。
3. `11_SCORING_AND_DECISION.md` §6 の「ただ一つの命題」に着手する。

### commit 記録（ローカル）

| 時刻 (JST) | 内容 | SHA |
|---|---|---|
| 07:3x | 00_PROGRESS 初版、code/（3 本の検査と出力） | 36887a9 |
| 08:0x | 01–06（文献、既存研究、現象、形式モデル、命題 N、定理 C、命題 R） | f4d206f |
| 08:2x | 07–11、統合版 PROJECT2_POS_FULL.md | cb92205 |
| 08:3x | 本表の更新（最終） | 会話の報告に記載 |

いずれもローカル commit。**リモートには未 push。**


---

<!-- appendix: 01_POS_PROBLEM_AND_LITERATURE.md -->
## 01 POS 論争の再構成と一次文献

検索日：2026-12-04（JST）。検索は Web 検索と公開 PDF の取得による。**本文を読めた範囲**を各項目に明記する。読めていない部分について内容を推測して書かない。

### 1. 読めた範囲の一覧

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

### 2. 論争の整理表

| POS 主張の具体的な版 | 対立する説明 | 実際に観測された入力・行動 | 既存結果で解決済みの部分 | 未解決の数学的問い | 反証可能性 |
|---|---|---|---|---|---|
| P1：決定的な極性疑問文は**ゼロ**（L&Y） | 「ゼロではなく 0.1–1%」（P&S） | Nina・Adam で極性 0、複雑主語の wh 疑問 0.045–0.068%（L&Y） | 頻度の数え方の対立は経験的に整理済み | 「ゼロ」と「稀」の差が学習にどれだけ効くかの定量 | コーパスの再集計 |
| P2：証拠は**少なすぎる**（L&Y の 1.2% 基準） | 少なくても十分（P&S） | 同上 | 1.2% 基準は他のパラメータ設定からの類推で、理論的な導出は無い | 必要な直接証拠量の理論値 | 年齢別の獲得時期との照合 |
| P3：**間接**統計証拠で足りる（R&C、PTR） | 間接証拠は浅い手がかりに依存（Kam et al.）、問いを取り違えている（BPYC） | n-gram の効果は表層の重なりに依存 | — | 間接証拠は「証拠」として働き得るのか、事前分布として働くのか | 表層の重なりを除いた人工言語 |
| P4：学習者は線形規則を**仮説空間に持たない**（Crain & Nakayama） | 一般的な単純性バイアスで足りる（PTR、Ahuja） | 子どもは線形型の誤り（*Is the boy who smiling is happy?）をしない（C&N の主張、本文未確認） | 誘導産出の結果は再現性が議論されている（未確認） | 必要なバイアスの「量」 | 誤り率と事後確率の対応 |
| P5：有限データでは全規則を排除できない（Gold 型） | 確率的学習なら極限で可能（Hsu–Chater–Vitányi） | — | Gold の不可能性と確率的極限学習はともに既知 | 有限標本での量的な交換関係 | — |

区別の注意（依頼書 §3.2）：「証拠がゼロ」（P1）、「少ない」（P2）、「利用しない」（P4 の一部）、「規則が一意に決まらない」（識別不能性、本研究の命題 N）、「有限データでは排除できない」（P5）は別の主張である。本研究の定理は主に識別不能性（P3・P4）と「少ない」（P2）の定量化に関わる。

### 3. 旗艦にできる問いの候補と、既存結果で済むかの判断

| 問い | 既存の教科書的結果で終わるか |
|---|---|
| Q1：診断例のない入力から H と L を区別できるか | **ほぼ終わる**。分布が一致すれば区別できない（識別可能性の定義）。新しいのは「平叙文が補助統計量（ancillary）になる」という形で POS の具体的な版に当てはめることだけ。→ 命題 N、定理 C（技術的新規性は低い） |
| Q2：制限 C と一般化 H の選択で、不在の罰則と必要なバイアスはどれだけか | 部分的。Hsu & Chater の MDL 量の見積もり、Hsu et al. 2017 の不在推論、PTW 2010 の overhypothesis が近い。**用法の結合強度による罰則の形の変化（線形と対数）と、間接証拠が罰則を増やす向き**は、今回確認した範囲の文献には無かった（ただし網羅的ではない）。→ 定理 E |
| Q3：「構造依存性」の制約は H を選ぶのに十分か | 既存の議論（Clark & Eyraud の代入可能性、PTR の文法型比較）は十分性の方向。**線形規則が弱等価な別文法上の構造依存規則になる**という観察を明示した文献は今回の検索では見つけられなかったが、既知の可能性は高い。→ 命題 R |

### 4. 参考文献（今回確認した書誌）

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

---

<!-- appendix: 02_EXISTING_WORK_AUDIT.md -->
## 02 著者の既存研究との接続・重複・使わない理由

確認した原稿（`main` 04b687c）：`01_fixed-h-cfg/main.tex`（abstract、§構成）、`07_Minimal_Observation_Is_Not_Enough/README.md`、`08_pacn-fixed-h-distributional-learning/README.md`、`09_typed-fcp-fkp/README.md`、`03_scl-compression/README.md`。過去の Project #2 ブランチは `20_FINAL_ASSESSMENT.md` と `08_FINAL_RECOMMENDATION.md` を読んだ。

### 1. 使ったもの

| 既存研究 | 今回の使い方 |
|---|---|
| TCS #1 の正例からの集合駆動再構成、Clark–Eyraud 型の代入可能性 | 命題 R の (d)：H の疑問文言語は「the boy」と「the boy who is swim」の文脈共有を保つが、L の疑問文言語はそれを壊す。代入可能性は H/L を選ぶ**バイアスの一例**として位置づけた（定理ではない）。 |
| 過去の探索の教訓「文字列の有限 typing は階層構造の典型例を扱えない」「Rec の非汎化は全学習器の不可能性ではない」 | 今回は学習器非依存の主張（定理 C）と、学習器の族ごとの主張（定理 E）を明確に分けた。 |
| 07「最小 observer と学習データの非一致」 | 「表現の大きさ」と「必要なデータ量」を別の量として扱う姿勢を継承。今回の b（事前の対数オッズ）とデータ量 m の交換は、その確率版にあたる。 |

### 2. 使わなかったもの・理由

| 既存研究 | 使わない理由 |
|---|---|
| 固定有限半群 typing、typed thickness、特徴データ符号長（TCS #1） | POS の診断領域は**訓練分布の台の外**にある。TCS #1 の特徴標本は台の中の正例を必要とし、診断例そのもの（複雑主語の疑問文）を含む特徴標本を前提にすると問題が消える。台の外への一般化は TCS #1 の定理の適用範囲外であり、勝手に拡張しない。 |
| MCFG、fan-out 2 | 英語の助動詞前置は CFG で十分記述でき、fan-out は本質的でない。 |
| PAC_n（08） | PAC は訓練分布と評価分布が同じ前提。POS は評価領域の確率が訓練でゼロまたは極小なので、PAC の誤差保証は診断領域について何も言わない（ε を ρ より大きく取れば自明に満たされる）。 |
| SCL・FCP/FKP（03, 09） | 文脈と核の記述量は「H と L のどちらが記述しやすいか」の一つの尺度にはなるが、命題 R が示すとおり、その差は文法族全体で定数（本族では規則 2 本・記号 9 個）であり、記述言語を変えると逆転し得る。旗艦の中心にしない。 |
| 安全合同・Rec 最適 observer（過去の階層案） | 階層案の結論どおり、束構造は学習の本質に対応しない。今回の問い（台の外への一般化）にも対応しない。 |

### 3. 独立性の判断

今回の主結果（定理 C・E、命題 N・R）は TCS #1 の定義・定理を一切使わない。TCS #1 との**重複は無い**。逆に言えば、TCS #1 の技術的資産を活かす研究にはなっていない（`11_SCORING_AND_DECISION.md` の実現可能性の項で考慮）。

---

<!-- appendix: 03_LINGUISTIC_PHENOMENA.md -->
## 03 対象現象・入力条件・競合分析

### 1. 第一候補：英語の極性疑問文の助動詞前置

- (1) The boy can swim. → Can the boy swim?
- (2) The boy who is smiling can swim. → Can the boy who is smiling swim?（主節の助動詞＝H）／*Is the boy who smiling can swim?（最初の助動詞＝L）

単純主語の文では H と L の出力は一致し、主語の中に助動詞を含む文（関係節つき主語）でだけ異なる。

### 1.1 競合仮説（すべて当初の仮説空間に入れる）

| 記号 | 規則 | 備考 |
|---|---|---|
| H | 主節（S 直下）の助動詞を前置 | 構造依存 |
| L | 文字列中の最初の助動詞を前置 | 線形 |
| C | 複雑主語の極性疑問文は文法的でない（単純主語でのみ倒置） | 制限（保守的） |
| H′ | 「who の直後でない最初の助動詞を前置」 | 本族では H と同じ写像（命題 R の注）。有限状態で書ける |

C を入れるのは、依頼書 §5.3(4)（不公平な競合の排除）と、L&Y の「決定的な極性疑問文はゼロ」という事実に対し、学習者が「その構文は存在しない」と結論する可能性を排除しないため。C は記述量の点で H・L と同程度（疑問文の主語を単純主語に制限する規則を 1 本加えるだけ）。

### 1.2 入力条件（一つずつ比較する）

| 条件 | 学習者が見るもの | 本研究での扱い |
|---|---|---|
| I1 | 平叙文の文字列（複雑主語を含む）＋単純主語の疑問文の文字列（対にしない） | 主条件。命題 N・定理 C・E はこの条件で成り立つ |
| I2 | I1 に加え、平叙文と疑問文の対 | 単純主語の対だけなら I1 と同じ結論（対の情報は H と L で一致）。命題 N の証明はそのまま通る |
| I3 | I1 に加え、意味（どの動詞にどの助動詞が係るか） | Berwick et al. 2011 の論点。複雑主語の**解釈**の証拠があれば H と L は区別できるが、それは診断例を別の形で入れることになる（§5.3(2) の漏洩） |
| I4 | 構造ラベル（主節の位置） | 上限比較のみ。ラベルがあれば H/L は自明に区別される |

### 1.3 診断領域と「直接証拠なし」の三つの意味

- 診断領域 𝒟：主語に助動詞を含む極性疑問文（τ_H(T_c) ∪ τ_L(T_c)）。
- (a) 有限標本に偶然現れない：ρ_Q > 0 だが m_Q ρ_Q が小さい → 定理 C の (1−ρ)^m、定理 E の誤導確率で扱う。
- (b) 訓練分布が構造的に除外：ρ_Q = 0 → 世界 C と区別できず、C を学ぶのが正しい推論（`09` の FR6）。
- (c) 入力の種類が違い観測できない：I1 で疑問文を平叙文と対にしないこと自体は、本族では情報を失わない（τ が単射で、主語の型が文字列から決まるため。`04` の事実 F2）。

### 1.4 交絡の点検

- 語彙・長さ：H と L の複雑出力は同じ語の多重集合・同じ長さ。局所 n-gram では「who の直後に助動詞が来ない」（L）か「who Aux」（H）かが違う。平叙文には「who Aux」しか無いので、bigram モデルは H を好む（R&C の効果の源。Kam et al. の批判どおり、これは言語に依存する表層の手がかり）。
- 記憶量・規則数：`06_NECESSITY.md` §3 で CFG の規則数・記号数を比較（差は定数）。

### 2. 経験的事実と理想化の区別

| 事実（文献で確認） | 理想化（本研究のモデル） |
|---|---|
| CHILDES の Nina・Adam で決定的な型の極性疑問文は 0（L&Y） | 疑問文の主語型は独立同分布 |
| 複雑主語の wh 疑問文は疑問文の 0.045–0.068%（L&Y） | ρ_Q の代理値として使う（`[CONDITIONAL]`） |
| 主節主語を修飾する関係節は子どもの発話で稀（Diessel） | ρ_D は未測定。表では仮の値を並べる |
| 子どもは L 型の誤りをしない（Crain & Nakayama 1987 の主張。本文未確認） | 産出は事後分布から抽出、または MAP |
| 玩具族の語「the boy who is swim」は英語として不自然 | 語彙は記号。統語骨格だけが重要 |

### 3. 第二候補・頑健性（今回は形式化のみ・未検証）

同じ数学が当てはまる条件は「二つの構文が範疇を共有し、一方の構文でだけある下位型が観測されない」ことである。候補：

- フランス語の接語倒置：Est-il parti? は可、*Est Jean parti? は不可（Jean est-il parti? の複合倒置を使う）。倒置構文の主語が接語代名詞に**制限**される C 型の言語事実。平叙文での「完全名詞句主語」の率 ρ_D は高いので、定理 E の罰則は数十例で大きくなる → 不在からの学習が容易という予測と整合（`[CONJECTURE]`、頻度は未測定）。
- 主語と動詞の一致の介在名詞句、島制約は、今回の形式化の対象外（判断：変換ではなく依存の局所性の問題で、別のモデルが要る）。

---

<!-- appendix: 04_FORMAL_MODELS.md -->
## 04 形式モデルの比較と採用モデル

### 1. 比較したモデル

| モデル | 内容 | 採否と理由 |
|---|---|---|
| M1 潜在構造＋変換 | 文法 G の導出木に変換 τ を施す。木は潜在 | **一部採用**。変換を導出上の写像として定義し、構造ラベルは学習者に与えない。ただし潜在木の同定（Clark 2013 型）は今回の定理の前提にしない |
| M2 分布的証拠の移送（代入可能性） | 平叙文での文脈共有を疑問文へ移す | **バイアスの一例として採用**（命題 R(d)）。旗艦にしない：Clark & Eyraud 2007 で既知、しかも「一つの共有文脈で合同」という強いバイアスそのもの |
| M3 一般バイアス（MDL・ベイズ） | 記述長／事前分布＋尤度 | **採用**（定理 E）。事前分布が答えを埋め込む危険（§5.3(3)）は、定理 C で「学習器非依存の部分」と「事前分布に依存する部分」を分けることで扱う |
| M4（提案）構文共有範疇＋用法パラメータ | 範疇の**台**（どの下位型が可能か）と構文ごとの**用法**（その下位型の頻度）を分け、用法の結合強度を (A, B) で表す | **主モデル**。H/L/C の三つ巴と、結合強度による不在罰則の形の違いを一つの式で扱える |

### 2. 主モデル M★ の定義（English version follows）

### 2.1 玩具族 𝔉（構文の骨格）

終端記号 Σ = D ∪ N ∪ AUX ∪ V ∪ P ∪ {who}。文法 G1：

```
S  → NP Aux VP
NP → D N | D N RC
RC → who Aux VP
VP → V | V P NP
```

平叙文の導出の集合 T（埋め込みの深さは無制限）を、**主語**が `NP → D N` のもの T_s（単純）と `NP → D N RC` のもの T_c（複雑）に分ける。

変換：
- τ_H(t) = a · NP(t) · VP(t)（a は S 直下の Aux）
- τ_L(t) = 文字列 yield(t) の最初の Aux を先頭へ移したもの

**事実 F1**（G1 は曖昧でない）[PROVED IN THIS RUN]：G1 の文では、主語の中と VP の中の Aux はすべて who の直後にあり、S 直下の Aux は who の直後にない（直前は N か V）。よって S 直下の Aux は「who の直後でない最初の Aux」として一意に決まる。NP と VP は右再帰で、各 who Aux VP の VP は次の「who の直後でない Aux」の直前または文末まで伸びるので、部分木も一意。深さ 2 まで全 1,144 文で機械的にも確認（`code/toy_grammars.py` (a)）。

**事実 F2**（分離条件）[PROVED IN THIS RUN]：(i) τ_H, τ_L は単射。(ii) t ∈ T_s なら τ_H(t) = τ_L(t)。(iii) τ_H(T_c), τ_L(T_c), τ_H(T_s) は互いに素。
証明：τ_H(T_s) の文は「Aux D N V…」で 4 語目が V、τ_H(T_c) は「Aux D N who Aux …」で 4 語目が who・5 語目が Aux、τ_L(T_c) は「Aux D N who V …」で 4 語目が who・5 語目が V（who の直後に Aux が無い）。この形で三つは互いに素。単射性：先頭の Aux を取り除き、τ_H なら「主語の直後」、τ_L なら「主語内の who の直後」に戻す位置が F1 と同じ議論で一意に決まる。(ii) は単純主語では最初の Aux が S 直下の Aux であることから。深さ 2 まで機械確認（同 (b)(c)）。∎

**注（H は有限状態でも書ける）**：F1 より、本族では τ_H =「who の直後でない最初の Aux を前置」。つまり H と L の違いは有限状態か否かではない（`09` FR4）。

### 2.2 確率的な世界

用法分布：θ ∈ [0,1] と、T_s, T_c 上の固定した確率分布 ν_s, ν_c（語彙などの撹乱成分）に対し
  π_θ(t) = (1−θ)·ν_s(t)（t ∈ T_s）、 θ·ν_c(t)（t ∈ T_c）。

世界 w = (Ψ, θ_D, θ_Q)、Ψ ∈ {τ_H, τ_L, C}：
- 平叙文 X_1, …, X_{m_D}：yield(t)、t ~ π_{θ_D}、独立。
- 疑問文 Y_1, …, Y_{m_Q}：Ψ(t)、t ~ π_{θ_Q}、独立。Ψ = C のときは θ_Q = 0 とし、出力は τ_H(t) = τ_L(t)（t ∈ T_s）。
- m_D, m_Q は固定（情報を持たない）。

F1・F2 より、各観測文字列から導出 t（したがって主語の型と、疑問文なら H 形か L 形か）が一意に読み取れる。データは十分統計量 (k_D, k_Q^H, k_Q^L) と撹乱成分に分解される。k_Q = k_Q^H + k_Q^L。

### 2.3 学習器

学習器は、データ Z から診断領域での振る舞い f(Z) ∈ {H, L, C}（複雑主語の疑問文をどの形で作るか、作らないか）を返す任意の（確率的でもよい）写像。

ベイズ学習器（定理 E）：仮説 H, L, C に事前重み π_H, π_L, π_C。撹乱成分 ν には三仮説で共通の事前分布を置く。用法パラメータの事前分布は三種：
- (U) 非結合：θ_D ~ Beta(α_D, β_D), θ_Q ~ Beta(α, β) が独立。
- (T) 結合：θ_Q = θ_D ~ Beta(α, β)。
- (K) 中心化階層：θ_Q | θ_D ~ Beta(κθ_D, κ(1−θ_D))。κ が結合の強さ（κ → ∞ で T、κ が小さいと U に近い）。

いずれも、平叙文を見た後の θ_Q の予測分布が Beta(A, B) になる（(K) は θ_D を推定値 ρ̂_D で置き換えた近似のとき）：
- (U)：(A, B) = (α, β)
- (T)：(A, B) = (α + k_D, β + m_D − k_D)
- (K)：(A, B) = (κρ̂_D, κ(1 − ρ̂_D))  `[CONDITIONAL]`（プラグイン近似）

A は「未観測の下位型（複雑主語）の事前＋間接の擬似出現数」、B は「単純主語の擬似出現数」。

### 3. English version of the core definitions

**Family 𝔉.** G1: S → NP Aux VP; NP → D N | D N RC; RC → who Aux VP; VP → V | V P NP. T = T_s ⊔ T_c by the subject expansion. τ_H(t) = a·NP(t)·VP(t) with a the S-level Aux; τ_L(t) fronts the leftmost Aux of yield(t).

**Fact F1/F2.** G1 is unambiguous; τ_H, τ_L are injective; τ_H = τ_L on T_s; τ_H(T_c), τ_L(T_c), τ_H(T_s) are pairwise disjoint.

**Worlds.** w = (Ψ, θ_D, θ_Q) with Ψ ∈ {τ_H, τ_L, C}. Declaratives are yields of i.i.d. draws from π_{θ_D}; questions are Ψ-images of i.i.d. draws from π_{θ_Q}, where π_θ = (1−θ)ν_s + θν_c; world C has θ_Q = 0.

**Learner.** Any measurable (possibly randomized) map f from data (X_{1..m_D}, Y_{1..m_Q}) to {H, L, C}. The (A,B)-Bayes learner has posterior predictive θ_Q ~ Beta(A, B) under H and L, and θ_Q ≡ 0 under C.

---

<!-- appendix: 05_INDIRECT_EVIDENCE.md -->
## 05 T1：間接的証拠の十分性 — 何が言え、何が言えないか

### 0. 結論

- **学習器に依存しない形の T1 は不可能**（障壁を証明）。主条件 I1 では、平叙文（間接証拠）の分布が H・L・C の三つの世界で**完全に同一**なので、平叙文はどれだけあっても世界を区別する情報を持たない（命題 N(i)、補助統計量）。
- 間接証拠の役割は三つに限られる（すべて証明つき）：
  1. **台の役割**：複雑主語の平叙文（または関係節つき名詞句）が 1 例あれば、関係節を持たない文法は尤度ゼロになる。関係節を含む名詞句の範疇を作ることだけが、尤度を通じた正の役割。
  2. **H と L の選択には尤度上の役割がゼロ**（命題 N(ii)(iii)）。役割は事前分布・記述長を通じてのみ（命題 R、`06`）。
  3. **H と C の選択では、用法を結合する学習器では負の役割**：複雑主語の平叙文が増えると、疑問文での不在の罰則が増える（定理 E の系 E3・E5、`07`）。
- 学習器を固定した相対的な T1 は成り立つ：(A, B) ベイズ学習器が誤導されない十分条件 b ≥ A·ln(1 + (n_δ−1)/B) + A/B（系 E2）。この条件は観測可能な率 ρ_Q と事前パラメータだけで書け、「間接証拠が十分なら十分」という循環ではない。

### 1. 命題 N（中立性・補助統計量）[PROVED IN THIS RUN]

**Proposition N.** Fix θ_D, θ_Q, ν. Let w_H = (τ_H, θ_D, θ_Q), w_L = (τ_L, θ_D, θ_Q), w_C = (C, θ_D, 0).
(i) The declarative sample X has the same law under w_H, w_L, w_C and is independent of the question sample Y.
(ii) For every data set z = (x, y) in which no question has a complex subject, P_{w_H}(z) = P_{w_L}(z) = (1−θ_Q)^{m_Q} · P_{w_C}(z).
(iii) For any Bayes learner whose prior over (θ_Q, ν) is the same under H and L, the posterior odds of H against L equal the prior odds whenever k_Q = 0; they are +∞ if some question is in H-form and none in L-form, and 0 in the reverse case.

*Proof.* (i) is the definition of the worlds. (ii) A simple question y has a unique preimage t_y ∈ T_s under τ_H and under τ_L (F2(i),(iii)), and τ_H(t_y) = τ_L(t_y) = y (F2(ii)). Hence P_{w_H}(Y_i = y) = P_{w_L}(Y_i = y) = π_{θ_Q}(t_y) = (1−θ_Q)ν_s(t_y), while P_{w_C}(Y_i = y) = ν_s(t_y). Multiply over i and use (i). (iii) Integrate (ii) against the common prior; an H-form complex question has probability 0 under every L-world by F2(iii), and conversely. ∎

日本語での要点：単純主語の疑問文しか無いデータは、H の世界と L の世界で確率が一字一句同じ。平叙文はどの世界でも同じ分布。よって「間接的な統計証拠」は、尤度の意味では H と L の区別に一切寄与しない。R&C の n-gram の効果や PTR の文法比較で H が勝つのは、**モデルの事前分布（仮説空間・平滑化・記述長）**の効果である。

**新規性**：低い（識別不能性の定義の当てはめ）。価値は、POS の具体的な版で「平叙文は補助統計量」という形に正確に述べたことにある。

### 2. 補題 S（台の役割）[PROVED IN THIS RUN]

文法の仮説 G1⁻ = G1 から `NP → D N RC` を除いたもの、を考える。k_D ≥ 1（複雑主語の平叙文が 1 例）または関係節つき名詞句が VP 内に 1 例あれば、G1⁻ のもとでデータの確率は 0。よって関係節つき名詞句を名詞句の範疇に含めることは、間接証拠 1 例で強制される。

これは自明だが、**間接証拠が担える唯一の尤度上の正の役割**であることを強調しておく：それは「複雑主語の疑問文が作れるための部品」を与えるだけで、作り方（H か L か）も、作ってよいか（H か C か）も決めない。

### 3. 相対的な T1（定理 E の十分性の向き）

詳細と証明は `07_TRADEOFF.md`。要旨：

**Corollary E2 (sufficiency direction).** In a world w_H with question complex-subject rate ρ > 0, the MAP (A,B)-Bayes learner with prior log-odds b = ln(π_H/π_C) outputs "restriction" before its first direct example with probability exactly (1−ρ)^{m*(b)}, where m*(b) = min{m : Φ_{A,B}(m) > b}. With n_δ = ⌈ln(1/δ)/(−ln(1−ρ))⌉, this probability is at most δ whenever

  b ≥ A·ln(1 + (n_δ − 1)/B) + A/B.

そして H と L の選択は、π_H > π_L であれば全期間で H（命題 N(iii)）。

この意味で「直接診断例がゼロのまま、正しい構造依存の一般化を確率 1−δ 以上で行う」学習器が存在し、その条件は観測可能な量（ρ と、学習器の A, B, b）で書ける。ただし定理 C により、同じ学習器は世界 L と世界 C では必ず誤る（`06`）。

### 4. 依頼書の「成功の最低ライン」との照合

> 直接診断例なしの非自明な族について、競合する規則を含む自然な設定で、証明つきの識別／学習上界を得ること。

- 学習器非依存の「識別」は不可能であることを証明した（命題 N、定理 C）。これは最低ラインの否定ではなく、最低ラインが**原理的に達成不能**であるという障壁の証明である。
- 学習器族を固定した「学習上界」（誤導確率 (1−ρ)^{m*} と、それを δ 以下にする b の十分条件）は得た。ただし数学としては Beta–二項の計算であり、深くない（`10` で監査）。

---

<!-- appendix: 06_NECESSITY.md -->
## 06 T2：帰納バイアスの必要性 — 保存則と構造相対性

### 1. 定理 C（保存則、等号つき）[PROVED IN THIS RUN]

**Lemma TV.** Let μ_s, μ_H, μ_L be the laws of τ(t) for t ~ ν_s, of τ_H(t) and of τ_L(t) for t ~ ν_c. By F2 they are mutually singular. Put P_H = (1−ρ)μ_s + ρμ_H, P_L = (1−ρ)μ_s + ρμ_L, P_C = μ_s. Then for every n ≥ 0,
  TV(P_H^{⊗n}, P_C^{⊗n}) = TV(P_L^{⊗n}, P_C^{⊗n}) = TV(P_H^{⊗n}, P_L^{⊗n}) = 1 − (1−ρ)^n.

*Proof.* 1 − TV(P, Q) = ∫ min(p, q) dλ for densities w.r.t. a dominating λ. Let S be a set carrying μ_s and null for μ_H, μ_L. On sequences in S^n, the densities of P_H^{⊗n}, P_L^{⊗n} equal (1−ρ)^n times that of μ_s^{⊗n}, and that of P_C^{⊗n} equals that of μ_s^{⊗n}. On any other sequence, at least one coordinate lies outside S; there P_C^{⊗n} has density 0, and P_H^{⊗n}, P_L^{⊗n} cannot both be positive (a coordinate outside S is H-form or L-form, never both). Hence ∫ min = (1−ρ)^n in all three cases. ∎

**Theorem C (conservation law).** Let w_H, w_L, w_C be as in Proposition N with θ_Q = ρ in w_H and w_L. For every (possibly randomized) learner f and every m_D, m_Q,
  P_{w_H}(f = H) + P_{w_L}(f = L) + P_{w_C}(f = C) ≤ 1 + 2(1 − (1−ρ)^{m_Q}),
with equality for the learner f* that answers C if no complex question was observed and otherwise the observed form. Moreover, for every f,
  P_{w_H}(f ≠ H) + P_{w_C}(f ≠ C) ≥ (1−ρ)^{m_Q}.   (C2)

*Proof.* The declaratives have a common law and are independent of the questions (Proposition N(i)), so the joint total variation between any two worlds equals that of the question samples, 1 − (1−ρ)^{m_Q} by Lemma TV. For a Markov kernel f and a ∈ {H, L, C}, |P_w(f = a) − P_{w′}(f = a)| ≤ TV(P_w, P_{w′}). Hence
P_{w_H}(f=H) + P_{w_L}(f=L) + P_{w_C}(f=C) ≤ [P_{w_C}(f=H) + TV] + [P_{w_C}(f=L) + TV] + P_{w_C}(f=C) = 1 + 2TV.
For f*: P_{w_C}(f*=C) = 1 and P_{w_H}(f*=H) = P_{w_L}(f*=L) = 1 − (1−ρ)^{m_Q}, which gives equality. (C2) follows from P_{w_H}(f=H) + P_{w_C}(f=C) ≤ 1 + TV. ∎

計算機検査：ρ ∈ {1/2, 1/10, 1/1000}, m ≤ 7 で最大値を厳密な有理数で計算し、等号を確認。ρ = 1/3, m ≤ 2 では全学習器（3^{3^m} 通り）を総当たりして確認（`code/conservation_check.py`、`ALL EQUAL`）。[EXPERIMENT ONLY の確認つき]

**Corollary C1（バイアスの必要性の量的形）.** μ := m_Q ρ と置く。P_{w_H}(f = H) ≥ 1 − δ なら
  P_{w_L}(f = L) + P_{w_C}(f = C) ≤ δ + 2(1 − (1−ρ)^{m_Q}) ≤ δ + 2μ.
つまり、期待される直接例の数 μ が小さい限り、英語（w_H）で正しく一般化する学習器は、平叙文と単純疑問文の分布が全く同じ二つの反実仮想言語（「線形英語」w_L と「制限英語」w_C）の**両方**で、ほぼ確実に誤る。どの学習器も、どの量の平叙文を与えても、これを避けられない。

**位置づけ**：技術は Le Cam の二点法そのもの（新規性：低）。新しいのは、(a) 三つの世界を同じ記述量・同じ間接証拠の自然な競合として構成したこと、(b) 定数まで一致する等号、(c) 支配する量が μ = m_Q ρ（期待直接例数）という観測可能量であること。Gold 型の結果とは異なり、これは i.i.d. 有限標本の主張であり、ρ > 0 なら m → ∞ で三世界は区別可能になる（必要性は**率**の現象）。ρ = 0（依頼書の (b)）では H, L, C は永久に区別できない。

### 2. 命題 R（構造相対性）[PROVED IN THIS RUN]

**Proposition R.** Let G2′ consist of the NP, RC and VP rules of G1 together with
  S → D N Aux VP,  S → D N who Aux Yc,  Yc → VP Aux VP.
Then (a) L(G2′) = L(G1), both are unambiguous, and there is a yield-preserving bijection between their derivations; hence every PCFG on G1 has a PCFG on G2′ with the same string distribution. (b) Let R_SD be the structure-dependent rule format "front the Aux that is an immediate daughter of S". Then R_SD applied to G1-parses is τ_H, and R_SD applied to G2′-parses is τ_L.

*Proof.* A G1 derivation with simple subject is S → [D N] Aux VP; send it to S → D N Aux VP with the same VP subderivation. A complex one is S → [D N [who Aux₁ VP₁]] Aux₂ VP₂; send it to S → D N who Aux₁ Yc, Yc → VP₁ Aux₂ VP₂. This is a yield-preserving bijection (inverse is evident), so (a) follows from F1 and the unambiguity of the NP/VP part; for PCFG weights give S → D N Aux VP probability 1−p and S → D N who Aux Yc probability p, where p is the G1 probability of NP → D N RC, and keep all other weights. (b) In G2′ the S-daughter Aux is the first Aux of the string in both S-rules (D N and D N who contain no Aux). ∎

機械確認：深さ 2 の全 1,144 文で、G2′ 上の R_SD ＝ 最初の Aux の前置（`code/toy_grammars.py` (b)）。

**系 R1.** 「規則は構造依存である（自分が推定した文法の構造に言及する）」というバイアスだけでは H を選べない。G1 と G2′ は平叙文の分布を全く同じにする（どの PCFG 重みでも）ので、平叙文からはどちらの構造かも決まらない。H を選ぶには **G1 の構成素構造を選ぶ**別のバイアスが要る。

候補となるバイアスの例：
- 代入可能性（Clark & Eyraud 2007）：D ∪ Q_H では「the boy」と「the boy who is swim」が (_, can swim) と (can, swim) の両文脈を共有する。D ∪ Q_L では前者だけを共有し後者を共有しない（同 (d)）。D ∪ Q_L は代入可能でない。 [KNOWN の趣旨。機械確認つき]
- 記述長：下の §3。

### 3. 記述長の差は定数（「Θ(n) の双対性」案の失敗）[PROVED IN THIS RUN（上界の比較のみ）]

| 文法 | 規則数 | 右辺の記号数 |
|---|---:|---:|
| G1 | 6 | 15 |
| G2′ | 8 | 24 |
| G1 ＋ Q_H（Q → Aux NP VP） | 7 | 18 |
| G1 ＋ Q_L を直接書く（Q → Aux D N VP ‖ Aux D N who Yc、Yc → VP Aux VP） | 9 | 27 |
| G2′ ＋ R_SD による疑問文（＝ Q_L） | 10 | 33 |

差は埋め込みの深さに依存しない定数（2 規則・9 記号）。最小文法の大きさの下界は証明していない（`[CONJECTURE]`：D ∪ Q_L の最小 CFG は D ∪ Q_H の最小 CFG より定数だけ大きい）。

**含意**：CFG 記述長による H の優位は数十ビット程度の**定数**で、命題 N により観測データはこの差を一切動かさない。したがって MDL 学習器は H を「永久に、しかし定数の差で」選ぶ。逆に、文字列変換の記述言語（「最初の Aux を前置」が 1 命令）では L が定数の差で優位になる。H と L を分けるのは、**どの記述言語で単純さを測るか**という事前の選択そのものである。

### 4. T2 の成功最低ラインとの照合

> T1 と同じ現象・同程度の記述量で、ある制約の有無によって本質的な学習可能性の差が生じることを示す。

- 定理 C は学習器非依存の下界で、競合三世界は同じ平叙文分布・同じ単純疑問文分布・定数差の記述量。単なる no-free-lunch ではなく、等号つきで、支配量 μ = m_Q ρ が特定されている。
- 「制約の有無による差」：H/L については、タイブレークのバイアスが有れば誤り 0、無ければ（π_H = π_L）誤り 1/2 が全期間続く。H/C については定理 E の閾値 b*（`07`）。
- 弱点：下界の技術は標準的。言語固有の生得知識が必要かどうかは、この定理からは**決まらない**（バイアスの出所は形式的に区別できない。`08` §5）。

---

<!-- appendix: 07_TRADEOFF.md -->
## 07 T3：刺激と事前制約の交換法則

### 0. 結論

H と C（一般化するか、制限するか）の選択について、間接証拠・直接証拠・事前バイアス・データ量の関係を**閉じた式**で与えた。

- 不在の罰則は Φ_{A,B}(m) = Σ_{j<m} ln(1 + A/(B+j)) = ln[(A+B)^{(m)} / B^{(m)}]（上昇階乗の比）で厳密に決まり、A·ln(1 + m/(A+B)) ≤ Φ ≤ A·ln(1 + (m−1)/B) + A/B。
- 誤導確率は厳密に (1−ρ)^{m*(b)}。誤導されないために必要十分に近いバイアスは b* ≈ A·ln(1 + ln(1/δ)/(Kρ))、K ∈ [B, A+B]。
- 平叙文 1 例の限界効果は厳密に計算できる：複雑主語の平叙文 1 例は罰則を **ちょうど ln(1 + m_Q/(A+B)) nat 増やす**（結合型学習器）。間接的な正の証拠が、間接的な負の証拠を強める。
- この交換は学習器非依存の下界（定理 C の (C2)）と一致し、MAP 学習器は下界の曲線上にある。

H と L の選択（構造依存性そのもの）には交換法則が**無い**：データは事前オッズを一切動かさない（命題 N）。

### 1. 定理 E（不在の罰則）[PROVED IN THIS RUN]

**Theorem E.** Suppose that under H (and under L) the posterior predictive law of θ_Q given the declarative sample is Beta(A, B) with A, B > 0, and that under C, θ_Q ≡ 0; the nuisance part ν has a common prior. Then for every data set with k_Q = 0 and m = m_Q,

  Φ_{A,B}(m) := ln [P(Z | C) / P(Z | H)] = Σ_{j=0}^{m−1} ln(1 + A/(B + j)) = ln Γ(A+B+m) − ln Γ(B+m) − ln Γ(A+B) + ln Γ(B),

and, for m ≥ 1,

  A·ln(1 + m/(A+B)) ≤ Φ_{A,B}(m) ≤ A·ln(1 + (m−1)/B) + A/B.

Moreover Φ_{A,B}(m) is strictly increasing in m and in A, and strictly decreasing in B (m ≥ 1). Also P(Z | H) = P(Z | L) (Proposition N).

*Proof.* Conditionally on the declaratives and on ν, a simple question has probability (1−θ_Q)ν_s(t) under H and ν_s(t) under C; the ν-factors are identical and cancel after integrating against the common prior. Hence P(Z|H)/P(Z|C) = E[(1−θ_Q)^m] with θ_Q ~ Beta(A, B), which equals B(A, B+m)/B(A, B) = Γ(B+m)Γ(A+B)/(Γ(B)Γ(A+B+m)) = ∏_{j<m} (B+j)/(A+B+j). Taking −ln gives the sum. For the bounds use x/(1+x) ≤ ln(1+x) ≤ x with x = A/(B+j): the lower terms are A/(A+B+j) ≥ ∫_j^{j+1} A/(A+B+t) dt, summing to A·ln((A+B+m)/(A+B)); the upper terms sum to A/B + Σ_{j=1}^{m−1} A/(B+j) ≤ A/B + ∫_0^{m−1} A/(B+t) dt. Monotonicity: each summand is positive, increasing in A and decreasing in B. ∎

数値確認：有限和と lgamma 形が 5 組で一致、上下界も成立（`code/exchange_law.py` 1/2）。

### 1.1 三つの学習器の (A, B)

| 学習器 | (A, B) | 根拠 |
|---|---|---|
| 非結合 (U) | (α, β) | θ_Q は平叙文と独立 |
| 結合 (T) | (α + k_D, β + m_D − k_D) | θ_Q = θ_D の事後分布 |
| 中心化 (K) | (κρ̂_D, κ(1−ρ̂_D)) | θ_D をプラグイン `[CONDITIONAL]` |

**Corollary E3（漸近形）.**
- (U) A, B 固定、m → ∞：Φ = A·ln m + ln(Γ(B)/Γ(A+B)) + O(1/m)。**対数的**。
- (T) m_D → ∞, k_D/m_D → ρ_D、m 固定：各項 → −ln(1−ρ_D)、よって Φ → m·ln(1/(1−ρ_D)) ≈ m ρ_D。**線形**（θ_Q = ρ_D を知っている学習器と同じ）。
- (K) Φ ≈ κρ_D·ln(1 + m/κ)：m ≪ κ で線形 mρ_D、m ≫ κ で対数 κρ_D ln(m/κ)。κ が線形相と対数相の切り替わり点。
（いずれも定理 E の上下界から直ちに従う。数値は `exchange_law.py` 4：比 1.000–1.04。）

### 2. 平叙文 1 例の限界効果 [PROVED IN THIS RUN]

**Corollary E5 (exact marginal value of one declarative, tied learner).** For the tied learner with current (A, B) and question exposure m ≥ 1:
- adding one complex-subject declarative ((A, B) → (A+1, B)) increases the absence penalty by exactly ln(1 + m/(A+B)) nats;
- adding one simple-subject declarative ((A, B) → (A, B+1)) changes it by ln(1 + m/(A+B)) − ln(1 + m/B) < 0;
- replacing a simple by a complex declarative ((A, B) → (A+1, B−1)) increases it by exactly ln(1 + m/(B−1)) (B > 1).

*Proof.* Φ_{A,B}(m) = Σ_{j<m} [ln(A+B+j) − ln(B+j)]. Each change is a telescoping difference: Σ_{j<m}[ln(A+B+1+j) − ln(A+B+j)] = ln((A+B+m)/(A+B)); similarly for the others. ∎

**解釈**：結合型の学習器にとって、複雑主語の平叙文（間接的な正の証拠）は、疑問文での不在を「より意外な不在」に変え、制限 C への傾きを強める。1 例あたりの効果は ln(1 + m_Q/m_D) nat 程度。**間接証拠が多いほど一般化しにくくなる**という、直観に反する予測を与える（`08` の実験 E1）。

### 3. 誤導確率と臨界バイアス [PROVED IN THIS RUN]

MAP 学習器（π_H > π_L を仮定）：H と L の比は常に π_H/π_L（命題 N）。H と C については、b := ln(π_H/π_C) として、k_Q = 0 かつ Φ(m) > b のとき C を出力する。m*(b) := min{m : Φ_{A,B}(m) > b}。

**Corollary E1 (recovery time).** B·(e^{b/A − 1/B} − 1) + 1 < m*(b) ≤ ⌊(A+B)(e^{b/A} − 1)⌋ + 1 (the left inequality when b > A/B).

*Proof.* From the upper bound of Theorem E, Φ(m) > b forces A·ln(1 + (m−1)/B) + A/B > b. From the lower bound, any m > (A+B)(e^{b/A} − 1) satisfies Φ(m) > b. ∎

**Corollary E2 (misleading probability).** In a world w_H with rate ρ, the MAP learner outputs C at some time before its first complex-subject question with probability exactly (1−ρ)^{m*(b)}. With n_δ := ⌈ln(1/δ)/(−ln(1−ρ))⌉, this probability is ≤ δ iff m*(b) ≥ n_δ, which
- holds whenever b ≥ A·ln(1 + (n_δ − 2)/B) + A/B, and
- implies b ≥ A·ln(1 + (n_δ − 1)/(A+B)).
The exact critical value is b*(δ) = Φ_{A,B}(n_δ − 1).

*Proof.* Let N be the index of the first complex question; P(N > n) = (1−ρ)^n. Before N, k_Q = 0, so the learner outputs C at time m < N iff m ≥ m*(b). Thus it is misled before N iff N > m*(b). The equivalence with n_δ is by definition of n_δ. The two conditions follow from Corollary E1 (sufficiency: Φ(m) ≤ A·ln(1+(m−1)/B) + A/B ≤ b for all m ≤ n_δ − 1; necessity: m*(b) ≥ n_δ and the upper bound of E1). Since Φ is increasing, m*(b) ≥ n_δ iff Φ(n_δ − 1) ≤ b. ∎

Monte Carlo（各 4,000 回）と厳密値の一致：例えば非結合 b = 9 で厳密 0.6669 対 0.6580、結合 b = 9 で 0.5310 対 0.5310（`exchange_law.py` 6）。

**Corollary E4（最適性）.** 定理 C (C2) より、どの学習器も各 m で P_{w_H}(f_m ≠ H) + P_{w_C}(f_m ≠ C) ≥ (1−ρ)^m。MAP 学習器は m = m*(b) で P_{w_C}(誤り) = 0, P_{w_H}(f_m ≠ H) = (1−ρ)^{m*} を達成するので、この下界の曲線上にある。つまり「世界 C で m* 回目までに制限を学ぶ」ことと「世界 H で確率 (1−ρ)^{m*} 以上で誤導される」ことは、**どの学習器にとっても**交換関係にあり、ベイズのバイアス b はその曲線上の位置を m*(b) ≈ K(e^{b/A} − 1) で決めるだけである。

### 4. 交換表（各証拠の価値、nat 単位、事後対数オッズへの寄与）

| 証拠 | H : L | H : C（結合型 T） | H : C（非結合型 U） |
|---|---|---|---|
| H 形の複雑主語疑問文 1 例 | +∞ | +∞ | +∞ |
| 単純主語の疑問文（j 番目） | 0 | −ln(1 + A/(B+j)) | −ln(1 + α/(β+j)) |
| 複雑主語の平叙文 1 例（疑問文 m 例の時点） | 0 | **−ln(1 + m/(A+B))** | 0 |
| 単純主語の平叙文 1 例 | 0 | +[ln(1 + m/B) − ln(1 + m/(A+B))] | 0 |
| 事前バイアス | b_HL（永久に不変） | b | b |

（表の各値は定理 E・系 E5 から。複雑主語の平叙文の「正の役割」は補題 S の台の形成だけで、尤度比には現れない。）

### 5. 数値例（`code/critical_bias_table.py`、δ = 0.05）

ρ_Q = 5×10⁻⁴ は L&Y の複雑主語 wh 疑問文の率を代用した `[CONDITIONAL]`。ρ_D は**未測定**で、表は仮定値。

| 学習器 | (A, B) | b*（nat） | b*（bit） |
|---|---|---:|---:|
| 非結合 α = β = 1 | (1, 1) | 8.70 | 12.6 |
| 結合 ρ_D = 5×10⁻⁴（= ρ_Q）, m_D = 10⁵ | (51, 99951) | 2.97 | 4.3 |
| 結合 ρ_D = 2×10⁻³（4 倍）, m_D = 10⁵ | (201, 99801) | 11.70 | 16.9 |
| 結合 ρ_D = 10⁻²（20 倍）, m_D = 10⁵ | (1001, 99001) | 58.51 | 84.4 |
| 中心化 κ = 1000, ρ_D = 2×10⁻³ | (2, 998) | 3.89 | 5.6 |

読み方：用法を構文間で結合する学習器では、必要なバイアスはおよそ (ρ_D/ρ_Q)·ln(1/δ) nat（m_D ≫ n_δ のとき。系 E3 (T) と E2）。平叙文と疑問文で複雑主語の率が近ければ数 nat で足り、疑問文のほうが 20 倍稀なら約 60 nat（ほぼ硬い制約）が要る。

### 6. 依頼書の最低ラインとの照合

> 抽象的な情報理論だけでなく、T1/T2 と共有する現象で定量的な比較ができること。

- 達成：同じ玩具族・同じ三世界で、上界（E2 の十分条件）と下界（C2）が一致する曲線を得た。量は「期待直接例数 μ = mρ」「(A, B)」「b」で、すべて観測可能量か学習器のパラメータ。
- 不足：指数→多項式のような相転移は無い。式の中身は Beta–二項の計算で、数学的には浅い。「ある独立の構造原理が学習資源をどれだけ節約するか」は、H/C については b ↔ m*(b) ≈ K(e^{b/A} − 1)（非結合で指数的、結合で線形に近い）として答えたが、H/L については「データは何も節約しない、節約するのはバイアスだけ」という答えになる。

---

<!-- appendix: 08_EMPIRICAL_BRIDGE.md -->
## 08 言語学への実証的な橋渡し

### 1. 必須の表

| 定理が示したこと | 言語学のどの主張に関係するか | 橋渡し仮定 | その仮定を検査するデータ | 反証条件 | まだ言えないこと |
|---|---|---|---|---|---|
| 命題 N：診断例の無い入力は、平叙文をいくら含んでも H と L を区別しない | R&C の「間接統計証拠」、PTR の「文法比較で H が勝つ」 | 子どもの入力は I1（文字列）型で、意味は複雑主語の助動詞の係り先を明かさない | 複雑主語の極性疑問文の有無と、意味手がかり（I3）の有無 | 子どもが複雑主語の解釈（どの動詞に助動詞が係るか）を入力から得ている証拠 | 意味つき入力（I3）での結論 |
| 命題 R：線形規則は弱等価な文法上の構造依存規則 | 「構造依存性が生得」という定式化（Chomsky, BPYC） | 学習者は文法を文字列から推定する | 構成素構造の手がかり（韻律、代名詞置換） | — | どの構成素バイアスを人間が使うか |
| 定理 C：英語で正しく一般化する学習器は、線形英語と制限英語の両方で誤る（期待直接例数 μ が小さいとき） | POS 一般。「バイアスは消去できない」の量的版 | 入力は i.i.d.、反実仮想言語の平叙文分布は英語と同じ | ρ_Q の実測（μ = m_Q ρ_Q） | μ が大きい（直接例が十分ある）なら定理は何も言わない | バイアスが生得か、学習済みか、一般認知か |
| 定理 E・系 E5：不在の罰則と、複雑平叙文がそれを強める向き（結合型） | 制限の学習（Hsu & Chater）、entrenchment、overhypothesis（PTW 2010） | 学習者は構文ごとの用法パラメータを (A, B) 型で扱う | 人工言語実験 E1・E2（下記） | E1 で ρ_D を上げても汎化率が下がらない → 結合型でない | 子どもの実際の (A, B) |
| 臨界バイアス b* ≈ A·ln(1 + ln(1/δ)/(Kρ_Q)) | 「どれだけの生得知識が要るか」 | 同上 | CHILDES での ρ_D, ρ_Q, m_Q | ρ_D/ρ_Q が大きいのに子どもが一般化する → 結合型の合理的学習者ではない | 単位（nat）を認知的な量に結び付けること |

### 2. 一般の理論言語学者にとって何が変わるか（一段落）

英語の助動詞前置をめぐる POS 論争は、論理的に独立な二つの問題を一つにまとめてきた。第一は**形の選択**（主節の助動詞か、最初の助動詞か）で、ここでは直接の診断例が無い限り、平叙文がどれだけ豊富でも入力は二つの規則を全く区別しない（命題 N）。したがって「間接的な統計証拠で足りる」という経験主義側の主張は、尤度の意味では成り立たない。成り立つのは学習器の事前分布（何を単純とみなすか）が決める部分だけであり、しかも「規則は構造に言及する」という制約だけでは足りず、どの構成素構造を採るかまで決める必要がある（命題 R）。他方、その事前の差は小さくてよい（定数ビット）。第二は**一般化の有無**（複雑主語の疑問文を許すか）で、ここでは不在そのものが証拠になり、その強さは子どもが聞いた単純疑問文の数・平叙文での複雑主語の率・構文間で用法を結び付ける強さから、閉じた式で計算できる（定理 E）。この第二の問題では、間接証拠を多く使う学習者ほど、かえって一般化しにくくなる。生得主義側の「証拠がゼロ」と経験主義側の「間接証拠がある」は、それぞれ別の問題について正しいことを言っており、決着に必要なのは二つの観測可能量、ρ_D/ρ_Q と m_Q の実測である。

### 3. コーパスでの検証手順（未実施）

- 資料：CHILDES の Brown（Adam, Eve, Sarah）、Suppes（Nina）、Manchester。公開条件は TalkBank の利用規約に従う。今回のセッションでは取得できなかった（ネットワーク許可外）。**件数を推測して書かない。**
- 測る量：
  - m_Q：大人の極性疑問文の数（年齢区間ごと）
  - ρ_Q：極性疑問文のうち主語が助動詞を含む（関係節・節つき）割合。L&Y は Nina・Adam で 0 件（決定的な型）。wh 疑問文では 0.045–0.068%。
  - ρ_D：平叙文のうち主節主語が助動詞を含む割合（未報告。今回の最大の空白）
  - κ の代理：構文間（平叙文・wh 疑問文・極性疑問文）の主語の複雑さの分布の類似度
- 区別：「0 件」「未調査」「推定上界」を分けて記録する。0 件の場合は 95% 上界 3/m_Q を報告する。
- 研究者用アノテーション（構文解析）は集計にのみ使い、モデルの入力にはしない。

### 4. 反証可能な予測と人工言語実験の設計（事前登録可能な形）

**E1（間接証拠の向き）**：成人の人工言語学習。訓練：平叙文（複雑主語の率 ρ_D を 5% と 30% で操作）＋単純主語の極性疑問文（m_Q = 20, 80, 320）。複雑主語の疑問文は 0。テスト：複雑主語の疑問文の文法性判断と産出。
- 結合型の合理的学習者：汎化率は ρ_D·m_Q とともに下がる。**ρ_D を上げると汎化率が下がる**（系 E5）。
- 非結合型：汎化率は ln m_Q とともにゆっくり下がり、ρ_D に依存しない（関係節が学べている限り）。
- 硬い制約（台の共有が固定）：汎化率は m_Q にも ρ_D にも依存しない。
- 三つの予測は互いに異なる。ニューラル系列モデル（LSTM・Transformer）を同じ刺激で訓練して比較する。

**E2（形の選択の不変性）**：E1 の参加者が複雑主語の疑問文を作るとき、H 形と L 形の比は、命題 N により ρ_D, m_Q に依存しないはず（合理的学習者なら事前オッズのみ）。依存するなら、その学習者は H/L を尤度でなく別の手がかり（表層 n-gram 等）で選んでいる。

**E3（κ の操作）**：予備訓練で、他の構文対（例：二つの文型）が主語分布を共有する言語（κ 大）と共有しない言語（κ 小）を学ばせる。κ が大きい条件で、本訓練の制限 C への傾きが強まる（線形相）と予測。PTW 2010 の動詞の overhypothesis の実験と同型。

倫理：成人参加者、同意取得、匿名化。子どもへの実験は行っていないし、行ったとは主張しない。

### 5. 形式的な事前制約から決まらないこと

定理は「事前の差 b がどれだけ要るか」を決めるが、b が言語固有の生得知識か、一般の認知バイアスか、発達の中で他の構文から学んだもの（例：κ を他の構文対から推定する overhypothesis）かは、形式的には区別できない。命題 R が示すとおり、H を選ぶバイアスの中身は「構成素構造の選び方」であり、それを代入可能性・韻律・意味のどれが担うかは経験的な問題である。

---

<!-- appendix: 09_COUNTEREXAMPLES_AND_FAILED_ROUTES.md -->
## 09 反例・破綻した仮定・失敗ルート

記録の訂正は履歴を残す。以下は今回のセッション内で、当初の見込みが否定されたもの。

### FR1 [COUNTEREXAMPLE]「非結合型の学習器は不在の罰則に強い（頑健）」

- 当初の見込み：非結合 (U) の罰則は α ln m（対数）、結合 (T) は mρ_D（線形）なので、U のほうが常に誤導されにくい。
- 反例：`exchange_law.py` 6 の初版（Monte Carlo、b = 8 nat, m_D = 20,000, θ_D = 10⁻³, θ_Q = 5×10⁻⁵）で、m_Q = 8,000 のとき「制限 C を結論」する確率は T で 0.182、U で 0.651。U のほうが早く誤導された。
- 原因：Φ_{A,B}(m) ≈ A ln(1 + m/K)。U は A, K がともに小さい（序盤に急、後で緩やか）、T は A, K がともに大きい（序盤は緩やか mρ_D、m ~ K を超えると係数 A の対数）。どちらが強いかは m と K の大小で入れ替わる。
- 訂正後の主張：定理 E の統一形と、系 E2 の臨界バイアス b* = Φ_{A,B}(n_δ − 1)。「どちらが頑健か」は (A, B) と n_δ で決まる。

### FR2 [FAILED ROUTE]「記述長の双対性：CFG では L が Θ(n) 高く、変換言語では H が Θ(n) 高い」

- 見込み：線形規則を CFG で書くには主語内の範疇ごとに「穴あき」版が要り、範疇数 n に比例して長くなる。
- 結果：玩具族では G2′ が G1 より規則 2 本・記号 9 個だけ大きく、埋め込みの深さに依存しない（命題 R・`06` §3）。再帰は共有の NP/VP 規則が担うため、差は定数。
- 残る可能性：主語内で助動詞を宿す**構造の種類**が n 種類あり、それぞれの後続部分が異なる族では、差が n に比例するかもしれない（`[CONJECTURE]`、最小文法の下界が必要で未証明）。

### FR3 [COUNTEREXAMPLE]「構造依存性のバイアスがあれば H が選ばれる」

- 命題 R：R_SD（S の直下の Aux を前置）を、平叙文の分布が同一の弱等価文法 G2′ に適用すると L になる。

### FR4 [COUNTEREXAMPLE]「H は有限状態で書けないので、線形バイアスの学習器には表せない」

- 本族では τ_H =「who の直後でない最初の Aux を前置」で、有限状態変換。H と L の違いは計算能力の階層の違いではない（`04` F1 の注）。目的語関係節（the boy who the girl is chasing can swim）を加えると「who の直後でない最初の Aux」は H と一致しなくなり、関係節の入れ子を無制限に許せば H は有限状態で書けなくなる。ただしそうした文は子ども向け発話でさらに稀で、本研究の族には入れていない。

### FR5 [FAILED ROUTE]「学習器非依存の T1（直接例なしの識別上界）」

- 命題 N(i)：平叙文は三世界で同分布（補助統計量）。よって直接例 0 のデータでは、どの学習器も H/L/C を区別できない。T1 を学習器非依存に述べることは原理的に不可能。依頼書 §5.3(1)「情報の欠如」の典型。
- 回避策として採ったもの：学習器族を固定した相対的な T1（系 E2）。

### FR6 [FAILED ROUTE / 注意]「(b) 型（訓練分布が構造的に除外）でも一般化は正しい」

- ρ_Q = 0 の世界は、データ分布として世界 C そのもの。そこで C を学ぶのは誤りではなく正しい推論。POS を (b) 型で定式化すると、「正しい一般化」の定義が訓練分布と矛盾する。英語の実態は (a) 型（ρ_Q > 0 だが小さい）であり、本研究は (a) を主とした。

### FR7 [FAILED ROUTE、未着手]「直接例の必要数の階梯（n / 1 / 0）」

- 構想：有限状態の Occam 学習器は助動詞を宿す関係節の型 n 種ごとに 1 例、範疇を学ぶ学習器は 1 例、代入可能性の学習器は 0 例。教授次元の計算で証明できる見込みだが、仮説クラスの設計に恣意性が大きく（§5.3(4) の危険）、時間の配分上見送った。

### 未解決補題（最小のもの）

- L1：主語内で助動詞を宿す構造が n 種類ある族で、D ∪ Q_L の最小 CFG の大きさが D ∪ Q_H のそれより Ω(n) 大きいか。
- L2：中心化モデル (K) で θ_D をプラグインせず積分した場合の Φ の上下界（m_D → ∞ で (K) の式に一致することの証明）。

---

<!-- appendix: 10_ADVERSARIAL_REVIEW.md -->
## 10 敵対的自己点検

**これは同じセッション内の自己点検であり、独立査読ではない。** 独立査読に回すべき箇所を §5 に挙げる。

### 1. 理論言語学者の視点

| 指摘 | 重さ | 対応 |
|---|---|---|
| 玩具族は英語の極性疑問文の一部（主語関係節つき、助動詞が who の直後）しか表さない。目的語関係節、wh 疑問文、do 支持、縮約（who's）を含まない | 重 | 結論は族に限定して述べた。命題 N・定理 C は分離条件 F2 だけに依存するので、F2 を満たす任意の拡張に移る。F2 が破れる（曖昧な）拡張では未検討 |
| Berwick et al. 2011 によれば、POS の核心は形と意味の対応（どの動詞に助動詞が係るか）であり、文字列の受理ではない | 重 | 入力条件 I3 として明示し、意味手がかりは診断例を別の形で入れることになると整理した。意味つき入力での定理は**得ていない** |
| 制限 C は人間言語に存在しない仮説で、競合として不自然では | 中 | フランス語の接語倒置のように、構文ごとの主語型の制限は実在する（`03` §3）。C を除くと「一般化するか」の問題が消え、不公平な比較になる |
| 「子どもは L 型の誤りをしない」の根拠（Crain & Nakayama 1987）を本文で確認していない | 中 | `[UNVERIFIED]` と明示。本研究の定理はこの経験的主張に依存しない |
| ρ_D（平叙文の複雑主語率）が未測定で、数値例は仮定 | 重 | 表に「仮定値」と明記。最優先の経験的作業として `08` §3 に手順 |

### 2. 学習理論家の視点

| 指摘 | 重さ | 対応 |
|---|---|---|
| 定理 C は Le Cam の二点法の直接の適用。新規性は無い | 重 | 認める。新しいのは三世界の構成と等号、支配量 μ の特定だけ |
| 定理 E は Beta–二項の周辺尤度の計算。系 E5 の望遠和も初等的 | 重 | 認める。価値は (A, B) による統一と、間接証拠が罰則を増やす向きの明示 |
| 学習器を MAP に限定している。事後抽出や逐次的な学習器では？ | 中 | 系 E4 で学習器非依存の下界 (C2) と比較し、MAP が下界曲線上にあることを示した。事後抽出の場合、H/L の産出誤り率は π_L/(π_H+π_L) で一定（データに依存しない）という系は得られるが、記録のみ |
| 中心化モデル (K) はプラグイン近似で、θ_D の事後の不確実性を無視 | 中 | `[CONDITIONAL]` と明記。未解決補題 L2 |
| i.i.d. の仮定。実際の入力は話題・場面で相関する | 中 | 相関があると有効標本数が減り、n_δ が増える方向。定量化はしていない |
| 撹乱成分 ν が三仮説で共通という仮定は、学習者が語彙分布を構文ごとに別に持つ場合に破れる | 中 | その場合も単純主語の疑問文の ν_s 部分は H/L/C で同じ形なので H:L の中立性は保たれる。H:C の式には ν の構文別パラメータの Occam 因子が加わるが、H と C で共通なら相殺 |

### 3. 形式言語・文法推論の研究者の視点

| 指摘 | 重さ | 対応 |
|---|---|---|
| G1 の非曖昧性と F2 の証明は概略的 | 中 | 深さ 2 までの全 1,144 文で機械確認。一般の深さの証明は「who の直後でない最初の Aux」の議論による。独立検証に回す |
| 記述長の比較は上界同士の比較で、最小文法の下界が無い | 重 | 認める（`06` §3、`09` FR2、L1）。次の最重要命題に選んだ（`11` §6） |
| 代入可能性での H/L の区別は Clark & Eyraud 2007 で既知の趣旨 | 中 | `[KNOWN]` 扱い。機械確認のみ |
| TCS #1 の適用条件の拡張はしていないか | — | していない。TCS #1 の定理は一切使っていない（`02`） |

### 4. 旗艦候補ごとの弱点まとめ

| 主張 | 弱める必要のある仮定 | 反例候補 | 最も近い先行結果 | 証明の最弱点 |
|---|---|---|---|---|
| 命題 N | F2（分離・単射） | 曖昧な文法、縮約 who's による表層の重なり | 識別可能性の定義、BPYC 2011 の論旨 | F2 の一般深さの証明 |
| 定理 C | i.i.d.、三世界で ν 共通 | 構文間で語彙分布が違う世界 | Le Cam 二点法 | なし（初等的） |
| 命題 R | — | — | Clark & Eyraud 2007 の議論（趣旨） | なし |
| 定理 E・系 E1–E5 | 事後予測が Beta(A,B) | 階層モデルで θ_D を積分する場合 | Hsu & Chater 2010、Hsu et al. 2017、PTW 2010、entrenchment | (K) のプラグイン |

依存関係：F1 → F2 → 命題 N → (Lemma TV) → 定理 C → 系 C1, C2；F2 → 定理 E → 系 E1 → 系 E2 → 系 E4（C2 を使う）；定理 E → 系 E3, E5。外部定理：Γ 関数の漸近形（Stirling、系 E3 (U)）のみ。

### 5. 独立査読に回すべき箇所

1. F1・F2 の一般深さでの証明（`04` §2.1）。
2. 定理 C の証明（`06` §1）。特に確率的学習器での不等式と、平叙文が補助統計量であることの使い方。
3. 系 E2 の必要条件・十分条件の添字（n_δ − 1 か n_δ − 2 か）。
4. 文献の網羅性：「不在の罰則が間接証拠とともに増える」という向きを、Hsu & Chater 2010 本文、Perfors et al. 2010 本文、Goldberg 2011・Ambridge らの preemption 研究が既に述べていないか。今回は abstract までしか確認していない。

---

<!-- appendix: 11_SCORING_AND_DECISION.md -->
## 11 採点・GO/NO-GO・次の最小命題

点数は主観的ルーブリックによる評価で、成功確率ではない。過去の 85・80・72・69・64 点を基準点にしない。

### 1. 現時点の証明済み成果のみの価値：**47 / 100**

| 項目 | 配点 | 点 | 根拠 |
|---|---:|---:|---|
| POS の具体的な版への回答 | 30 | 17 | 助動詞前置の POS を「形の選択（データ中立、タイブレークのみ）」と「一般化の有無（不在が証拠、閉じた式）」に分解し、両方に証明つきの答えを与えた（命題 N・R、定理 C・E）。ただし非識別性と「事前分布が決める」という骨子は Perfors ら・BPYC・Clark & Eyraud の議論の中に既にある |
| 実際の現象への説明力・検証可能性 | 25 | 11 | 反証可能な予測 E1–E3 を設計（特に「複雑平叙文が増えると一般化が減る」）。ρ_D は未測定、実験は未実施 |
| 数学的定理の強さ | 20 | 7 | 証明は正しく等号つきだが、技術は Le Cam の二点法と Beta–二項の計算 |
| 先行研究を超える新規性 | 15 | 5 | 系 E5 の向き、H/L と H/C の分解、構造相対性の明示は新しい可能性があるが、関連文献は abstract までしか確認していない（減点） |
| 実現可能性 | 10 | 7 | 著者が全証明を追える。ただし著者の主な技術資産（分布学習・有限 typing）をほとんど使わない |

### 2. 最も有望な未解決命題が成立した場合の価値（条件付き）：**64 / 100**

条件：§6 の命題 P★（記述長の差が Θ(n) で増える）が証明され、かつ実験 E1・E2 で予測が支持される場合。数学の強さが 7 → 12、新規性が 5 → 9、検証可能性が 11 → 15 程度に上がる見込み。言語学の具体的な論争（PTR の「コーパスが豊かになるほど階層文法が有利になる」観察）に初めて定理の形の説明を与えるが、それでも「POS の謎を解いた」水準ではない。

### 3. 研究継続の妥当性：**50 / 100**

- 正：問いの立て方（二つの問題の分離）は明快で、経験的に検証できる。著者が自分で全部検証できる。
- 負：旗艦として必要な数学の深さが出ていない。深くなりそうな方向（最小文法の下界、潜在構造つきの一般化）は、POS への寄与よりも形式言語の技術問題になりやすい。

### 4. TCS #1 との独立性

完全に独立（TCS #1 の定義・定理を使っていない）。裏返せば、TCS #1 を超える研究として位置づける根拠も無い。

### 5. 判定：**方向転換**

- やめるもの：「POS の謎を数学で解く旗艦定理」を、この枠組み（変換＋ベイズ）で狙い続けること。定理 C・E の技術はこれ以上深くならない。
- 残すもの（二つ、優先順）：
  1. 認知科学向けの短い理論論文＋事前登録実験：「Two problems in one: form selection is data-neutral, generalization is an exchange law」。命題 N・R、定理 C・E、実験 E1・E2。投稿先候補は *Cognitive Science* 系（判断は著者）。
  2. 形式言語の小論文：命題 P★（§6）。著者の文法サイズ・特徴データの技術が活きる。
- 著者が判断すべきこと：(a) Project #2 を「数理言語学の旗艦」から「理論＋実験の短報」に格下げしてよいか。(b) CHILDES の実測（ρ_D, ρ_Q）を自分で行うか、共同研究者に依頼するか。(c) 人工言語実験を行う環境（倫理審査を含む）があるか。

### 6. 次に研究する場合の、ただ一つの最重要数学的命題

**命題 P★（構造依存の一般化の記述長の利得は、主語内構造の種類数に比例して増える）**

*Definition.* For n ≥ 1, let G_n: S → NP Aux V; NP → D N | D N R; R → r_i Aux v_i (i = 1..n), with pairwise distinct terminals r_i and v_i (n kinds of aux-hosting subject modifiers; recursion omitted in the first version). Let D_n = L(G_n), Q_{H,n} = τ_H(D_n) = {Aux D N V} ∪ {Aux D N r_i Aux v_i V}, Q_{L,n} = τ_L(D_n) = {Aux D N V} ∪ {Aux D N r_i v_i Aux V}. Let |G| be the total length of right-hand sides. (Upper bounds: D_n ∪ Q_{H,n} has a grammar of size 3n + O(1) by adding Q → Aux NP V; D_n ∪ Q_{L,n} has one of size 5n + O(1) by adding R′ → r_i v_i. A shared form R → r_i X_i, X_i → Aux v_i | v_i overgenerates, since the subject of a declarative would then admit r_i v_i.)

*Claim.* min{|G| : L(G) = D_n ∪ Q_{L,n}} − min{|G| : L(G) = D_n ∪ Q_{H,n}} = Θ(n).

- 量化：上界 O(n) は明示的な文法で即座に出る（各 i について穴あきの規則を 1 本）。本体は下界 Ω(n)。
- 成功条件：下界の証明（例えば、各 i について「r_i の直後に v_i が Aux を挟まずに来る」出現を生成する規則が、平叙文側の規則と共有できないことの数え上げ）。
- 反証条件：r_i と v_i の対応を共有する o(n) 個の補助規則で D_n ∪ Q_{L,n} を正確に生成する文法の構成。
- 第一手：n = 1, 2, 3 で最小文法を（右辺長の上限つきで）全探索する検査器を書き、差が 2n + O(1) で増えるかを見る。
- 根拠：命題 N により、H/L の選択はデータでは動かず記述長の差だけで決まる。その差が定数なら、構造依存の一般化は「小さな一定のバイアス」で説明される。差が n に比例して増えるなら、**平叙文から学んだ主語内構造が豊かになるほど、線形規則が高くつく**ことになり、間接証拠が事前分布を通じて働く仕組みに初めて非循環的な定理を与える（PTR の Level 1–6 の観察の説明候補）。

### 7. 著者が自分で読み、証明を追うべきもの（3〜5 件）

1. 本研究の定理 C（`06` §1）と Lemma TV：全体の論理の土台。15 分で追える。
2. 本研究の定理 E と系 E5（`07` §1–2）：Beta 関数と望遠和。
3. Perfors, Tenenbaum & Regier 2011, *Cognition* 118：§2–3 と Table 2、特に型単位とトークン単位の尤度の違い（p.320）。系 E5 と直接関係する。
4. Hsu & Chater 2010, *Cognitive Science* 34：MDL による制限学習のデータ量の見積もり。定理 E との重複の確認。
5. Clark & Eyraud 2007, *JMLR* 8：代入可能性と助動詞前置の扱い（命題 R(d) の既知性の確認）。

---

## 付録 code/README.md
### code/ — 再現手順

すべて Python 3（標準ライブラリのみ）。乱数を使うものは seed 固定（20261204）。

| スクリプト | 検査する主張 | 実行 | 出力 |
|---|---|---|---|
| `conservation_check.py` | 定理 C の等号（最適学習器の和 = 1 + 2(1−(1−ρ)^m)）。ρ ∈ {1/2, 1/10, 1/1000}, m ≤ 7 は厳密有理数、ρ = 1/3, m ≤ 2 は全学習器の総当たり | `python3 -I conservation_check.py` | `conservation_check_output.txt`（`ALL EQUAL`） |
| `exchange_law.py` | 定理 E の有限和と lgamma 形の一致、上下界、k_D に対する単調性、中心化モデルの近似、回復時間、誤導確率 (1−ρ)^{m*} の厳密値と Monte Carlo の一致 | `python3 -I exchange_law.py` | `exchange_law_output.txt`（`ALL CHECKS PASSED`） |
| `critical_bias_table.py` | 系 E2 の臨界バイアス b* = Φ(n_δ − 1) と上下界の表 | `python3 -I critical_bias_table.py` | `critical_bias_table_output.txt` |
| `toy_grammars.py` | 事実 F1・F2（非曖昧性・分離）、命題 R（G2′ 上の構造依存規則 = 線形規則）、代入可能性の文脈の証人（深さ ≤ 2、1,144 文） | `python3 -I toy_grammars.py` | `toy_grammars_output.txt`（`ALL CHECKS PASSED`） |

注意：
- Monte Carlo（`exchange_law.py` 6）は二項分布の代わりに、最初の直接例までの待ち時間を幾何分布で直接生成している（厳密）。FR1 の反例を見つけた初版（Poisson 近似で k_D, k_Q を生成）はこの節に置き換えた。初版の出力値は `09` FR1 に転記してある（`poisson()` 関数は残置、未使用）。
- 有限の列挙・有限の m での確認は、無限族についての証明の代わりではない（`[EXPERIMENT ONLY]`）。証明は `05`–`07` を参照。
- 玩具族の語彙（the boy who is swim など）は英語として不自然だが、統語骨格だけが意味を持つ。
