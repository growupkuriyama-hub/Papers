# THEOREM LEDGER — 論文10 Round 1（2026-12-05）

既知性：K = 既知の直接特殊化／標準、P = 部分的に新しい可能性（未確定）、? = 未調査。
本文番号は `main.tex`（コンパイル済み）のもの。

| ID | 主張（要約） | status | 証明 | 実験 | 既知性 | 本文 |
|---|---|---|---|---|---|---|
| L-N | D 一致は木の合同 | proved | 04, main Lem 2.2 | — | K | ✔ Lem 2.2 |
| A1 | AND/XOR 分離 τ = 2^{n+1}−1 / 2n+1、θ = 1 | proved（原稿を監査） | 03, Prop 3.1 | E2a | K（初等） | ✔ |
| A1' | G_n の言語は AND・XOR とも h-代入可能でない（n≥1） | proved | Prop 3.1 後の段落 | E3'' | — | ✔（注意） |
| A2 | 加法的 observer 上界（原稿版、canonical derivation） | proved（監査で正しい） | 03 | — | P | 置換（Rem 3.7 で言及） |
| A3a | 多穴文脈の語表示 | proved | Lem 3.3 | — | — | ✔ |
| A3b | 共役移送公式 | proved | Lem 3.4 | — | — | ✔ |
| A3c | 零積ブロック／Davenport | proved | Lem 3.5 | — | K | ✔ |
| A3 | **Theorem A**：線形群 observer で τ ≤ θ + (κ−1)μ(1+(r−1)θ) | proved | Thm 3.6 | E2b（違反0） | P（非可換拡張は新しい可能性） | ✔ |
| A4 | 一般有限代数で τ ≤ Σ_{i<μ} r^i | proved（標準） | Rem 3.7 | — | K | ✔（注記） |
| A5 | μ 依存の必要性：巡回 Z_q・unary の族で θ=m, μ=τ=mq（gcd(m,q)=1） | proved | Prop 3.8 | exp_round1b（31 組） | K（初等、CRT） | ✔ |
| D | **Theorem D**：2 元代数の代表長二分法（affine ⇔ P、非 affine ⇒ E） | proved | Thm 3.9 | E2c | P | ✔ |
| B1 | B_h の健全性・単調性 | proved | Thm 4.2 | E4 | K | ✔ |
| B1t | 更新時間 O(r n_S log n_S) | proved | Prop 4.3 | — | K | ✔ |
| B2 | 特徴標本 K(G,h)、\|\|K\|\| ≤ (N+P')N(1+rτ) | proved | Thm 4.4 | E4, E4b | K（量的形は明示化） | ✔ |
| B3 | 線形群 observer で \|\|K\|\| = O(\|\|G\|\|³(θ+1)) | proved | Cor 4.5 | — | P | ✔ |
| B4 | 保守的版は TxtEx 同定 | proved | Rem 4.6 | — | K | ✔ |
| C-3el | 依頼書の 3 元族（C1–C4）は正しい | proved（監査） | 05 | E3' | — | Remark 5.5 で言及のみ |
| C1 | L_n, L_n^- の文法、θ = n+1、τ = 2^{n+1}−1 | proved | Lem 5.1 | E3 | — | ✔ |
| C2 | L_n は型なし代入可能、フィルタ補題、L_n^- ∉ 𝒞_{h⊕}（n≥2） | proved | Lem 5.2 | E3 | フィルタ補題は 02-v3 の木版 | ✔ |
| C3 | **Theorem C**：任意の set-driven（両方に特徴標本）で b_n ∈ K、任意の TxtEx learner の locking sequence に b_n | proved | Thm 5.3 | E4（例示） | 論法 K（02-v3 rare-type）、族は P | ✔ |
| C4 | 同 carrier・同署名の分離（⊕ 多項式、∧ 指数） | proved | Cor 5.4 | — | P | ✔ |
| O1 | 他の非 affine 2 元 observer での学習データ下界 | unattempted/open | — | — | ? | Open Problem 7.1 |
| O2 | Σ={a,b,f}、h_∧ のクラスは多項式データか | **refuted（否定的に解決）**：marker 族で指数下界 | Lem 5.7, 5.8, Thm 5.9 | exp_marker（n≤4 全列挙） | P | ✔ |
| O2' | Σ={a,b,f} での素朴な2構成（f(x,a) パディング、b 葉深さ n）は h_∧-代入可能でない | proved（明示的証拠） | Rem 5.6 | exp_round1b、手計算 | — | ✔ |
| O3 | 一般有限代数の P/E 分類、非線形群項 | open | — | E2d（情報のみ） | ? | Open 7.2 |
| O4 | Σ 文法への移送 | open | 06 表 | — | ? | Open 7.3 |

撤回した主張：なし（初稿 main.tex の「Provisional additive-observer bound」は正しかったので撤回ではなく置換）。
訂正した記述：G_n^- の reduced 性と規則数、AND/XOR 族の非代入可能性の証拠文脈（08 #5, #13）。


## Round 1b 追記（2026-12-05 22:30 JST）
- Prop 3.8（tightness）、Example 4.7（L_1 の作業例）、Remark 5.6（unary 記号の役割）、表1（結果のまとめ）を追加。Theorem D の番号は 3.8 → 3.9 に移動。

## Round 1c 追記（2026-12-05 23:00 JST）
| ID | 主張 | status | 証明 | 実験 | 既知性 | 本文 |
|---|---|---|---|---|---|---|
| C5 | marker 族 M_n（Σ'={a,b,f}）：文法 O(n)、θ=4n−1、β_n（2^{n+2}−3）が唯一の値1 | proved | Lem 5.7 | exp_marker | — | ✔ |
| C6 | M_n は型なしで代入可能（役割の一意性）、M_n^- ∈ 𝒞_{h∧}、M_n^- ∉ 𝒞_{h⊕}（n≥2） | proved | Lem 5.8 | exp_marker | — | ✔ |
| C7 | **Theorem 5.9**：{a,b,f} 上の h_∧ で学習者一般の指数下界 | proved | Thm 5.9 | — | P | ✔ |
| C8 | Prop 3.1 の AND/XOR は学習データでも分離（Cor 5.10） | proved | Cor 5.10 | — | P | ✔ |
| O1' | 他の非 affine 2 元演算の学習データ下界（marker 補題の一般化） | open | — | — | ? | Open 7.1 |
本文の番号：Remark 5.6（直接の代用は失敗）、Lemma 5.7, 5.8、Theorem 5.9、Corollary 5.10。Open Problem 7.1 を更新（旧 (a) は解決、(b) を一般化した形に）。

## Round 1d 追記（2026-12-05 23:40 JST）
| ID | 主張 | status | 証明 | 実験 | 既知性 | 本文 |
|---|---|---|---|---|---|---|
| RL | **役割補題**：(D) 規則の右辺が相異なる、(R) 同じ左辺・記号の二規則は2箇所以上で異なる ⇒ L(G) は代入可能 | proved | Lem 5.11 | exp_role_lemma（723 文法、反例 0） | **本質的に既知**：Sakakibara の 0-可逆（決定的・reset-free・最終状態1つ）木オートマトンの文脈性（López–Sempere–García 2004 Lemma 3.1, Thm 3.4、要約経由で確認）。本文 Remark 5.12 で帰属 | ✔ |
| DD | **Theorem 5.13（データ二分法、Σ'={a,b,f}）**：h(a)≠h(b) の 2 元 observer で、f affine ⇒ 多項式データ、非 affine ⇒ 規則 ≤4n+2・θ≤8n の族で学習者一般に 2^{n+2}−3 | proved | Thm 5.13 | exp_dichotomy（8 演算、n≤4 全列挙、n≤10 θ） | P | ✔ |
| DDc | **Corollary 5.14**：(i) affine ⇔ (ii) 代表長多項式 ⇔ (iii) B_h が多項式特徴標本 ⇔ (iv) ある set-driven operator が多項式特徴標本 | proved | Cor 5.14 | — | P | ✔ |
| O1'' | 任意署名・3 元以上への拡張 | open | — | — | ? | Open 7.1 |
旧 O1'（非 affine 2 元のデータ下界）は Σ'={a,b,f} について解決。

## Round 1e 追記（2026-12-05 22:55 JST）
| ID | 主張 | status | 証明 | 実験 | 既知性 | 本文 |
|---|---|---|---|---|---|---|
| GD | **Theorem 5.15（任意署名の 2 元二分法）**：h 全射の 2 元 observer で、全演算 affine ⇒ 多項式データ、そうでなければ規則 ≤4n+c・θ≤c(n+1) の族で学習者一般に 2^n 以上 | proved | Thm 5.15 | exp_general_sig（手選び 4 署名 n≤3、ランダム 230 代数 n≤2） | P | ✔ |
| GDc | **Corollary 5.16**：任意署名で (i) affine ⇔ (ii) 代表長多項式 ⇔ (iii) B_h 多項式データ ⇔ (iv) ある set-driven operator 多項式データ | proved | Cor 5.16 | — | P | ✔ |
| O1''' | 3 元以上で P ⇔ データ多項式か | open | — | — | ? | Open 7.1 |

本文番号（Round 1e 最終）：Lemma 5.11（役割補題）、Remark 5.12（0-可逆性との関係）、Theorem 5.13 / Corollary 5.14（{a,b,f}）、Theorem 5.15 / Corollary 5.16（任意署名）。

## Round 1f 追記（2026-12-05 23:30 JST）
| ID | 主張 | status | 証明 | 実験 | 既知性 | 本文 |
|---|---|---|---|---|---|---|
| CC | Def 5.17 conjunctive context (Γ, R)：h_Γ(p,p') ∈ R ⇔ p,p' ∈ R | 定義 | Def 5.17 | — | — | ✔ |
| CCT | **Theorem 5.18**：任意の有限 observer で conjunctive context があれば、O(n) 規則・θ=O(n) の族で τ ≥ 2^n、学習者一般に 2^n 以上のデータ | proved | Thm 5.18 | exp_conjunctive | P | ✔ |
| CCC | **Corollary 5.19**：(1) 2 元では conjunctive context ⇔ 非 affine、(2) 半束演算は conjunctive、(3) 線形群 observer か conjunctive context を持つ observer では代表長多項式 ⇔ データ多項式 | proved | Cor 5.19 | — | P | ✔ |
| O7.1 | P を持たない有限代数は必ず conjunctive context を持つか | open（予想としては述べない） | — | — | ? | Open 7.1 |

## Round 1g 追記（2026-12-05 23:50 JST）
| ID | 主張 | status | 証明 | 実験 | 既知性 | 本文 |
|---|---|---|---|---|---|---|
| KD | **Thm 3.10**：κ_D < ∞ ⇒ 代表長多項式 | proved | Thm 3.10 | exp_kappa | P | ✔ |
| RK | **Prop 3.11**：cost ranking ⇒ 代表長多項式 | proved | Prop 3.11 | exp_ranking | P | ✔ |
| RC | 相対・rooted conjunctive context でも Thm 5.18 が成立 | proved | Thm 5.18（拡張） | exp_relative_check | P | ✔ |
| DEC | Prop 5.20：conj の存在・κ_D・順位付けは決定可能 | proved（(2) は抽象化＋ポンピングの証明） | Prop 5.20 | — | — | ✔ |
| T3 | **Prop 5.21（計算機援用）**：3 元・二項演算・全定数で E 18606 / P 849 / 残り 228（24 類） | computed | Prop 5.21 | exp_three_element_rel 他 | — | ✔ |
| ✗ | κ（全 B）有限 ⇔ P は誤り（κ=∞ でも P の例あり）。κ_D に修正 | refuted/corrected | 03 | exp_kappa | — | 撤回（本文に入れず） |
| O7.1' | P を持たない有限 observer は（相対・rooted を含む）conjunctive context を持つか。残り 24 類が最初の試金石 | open | — | — | ? | Open 7.1 |
本文番号の変化：Theorem D は 3.12。

## Round 1h 追記（2026-12-06 00:30 JST）
| ID | 主張 | status | 証明 | 実験 | 本文 |
|---|---|---|---|---|---|
| LC | Prop 3.12 layered cancellation | proved | Prop 3.12 | exp_hier | ✔ |
| CG | Thm 3.13 congruence criterion | proved | Thm 3.13 | exp_congruence | ✔ |
| T3' | **Theorem 5.21（計算機援用）**：Σ_3 の全 19683 演算を分類（E 18606 / P 1077、未認定 0）。Σ_3 では P ⇔ データ多項式 ⇔ （相対）conj なし | computed（判定手続きは proved） | Thm 5.21 | exp_classify_final 他 | ✔ |
| O7.1'' | 一般の有限 observer で同値か | open | — | — | Open 7.1 |
本文番号：Theorem D は 3.14。
