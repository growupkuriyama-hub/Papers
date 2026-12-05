# 01 — Asset audit（10原稿の実物監査）

全ファイルは `origin/main` = `ac993f8942c68b6fa0453e7b01e3bbcd0b44e1dc` の実ファイル（shallow clone）から読んだ。
リンク形式: `https://github.com/growupkuriyama-hub/Papers/blob/ac993f8942c68b6fa0453e7b01e3bbcd0b44e1dc/<path>#L<line>`。
ラベル `[ASSET]` = 原稿の主張（今回の証明ではない）。`[READ]` = 今回逐語で読んだ範囲、`[STATEMENT]` = 定理文のみ、`[ABSTRACT]` = 要旨のみ。

## 0. blob SHA と読んだ範囲

| ID | path | blob SHA | 行数 | 今回読んだ範囲 |
|---|---|---|---:|---|
| 06 | `06_ofet/main.tex` | `eb738ac8cd3d8c2b3f06e76b631d9d006d56bb1e` | 5802 | [READ] 34–140（題・要旨・序論）, 1242–1460（X_{k,r}, slot/idx observer, additive locking 冒頭）, 1880–2135（hierarchical envelope, K_◇, half-slot rigidity, masked Horn）, 2380–2470（critical-matching package）, 2600–2640, 4636–4700（protected Horn half-cubes）, 5487–5600（rank-4 census, D4 split）; ancillary `ofet_rank4_ordered_audit_v32.py`（全行、今回再実行）|
| 07 | `07_Minimal_Observation_Is_Not_Enough/main.tex` | `5161d73c79ef2468fcead694f58216d2192ee4f3` | 1465 | [ABSTRACT]+ラベル一覧。R_{m,q}・X_{k,r} の詳細は過去アーカイブ 08-competition §2（main @04b687c で逐語監査済み、本文同一 blob かは未照合）を参照 |
| 03 | `03_scl-compression/main.tex` | `63bdd01571d24f18b9ece3f0a4756cd40660925e` | 3696 | [ABSTRACT], [READ] 800–840（ladder, strict-ladder family）, ラベル一覧 |
| 08 | `08_pacn-fixed-h-distributional-learning/main.tex` | `0cbd7339aae9b124bdaaa9c91383b45290297646` | 2019 | [ABSTRACT], [READ] 1795–1870（observation-separation, architecture-vc）, ラベル一覧 |
| 02-v3 | `02-v3-cfg-typing-classification/main.tex` | `3bcca8b6bd0779e1d87e7a4fcc080440d3b5ba1d` | 2207 | [ABSTRACT], ラベル一覧 |
| 02-v4 | `02-v4-fixed-s-mcfg/main.tex` | `079d3cf6d30e74409992fd38ba69583361e59295` | 12626 | open problem 箇所のみ grep（l.34, 90–130, 180）。compendium 本体は未精読 `[PARTIAL]` |
| 02-v5 | `02-v5-mcfg-regular-skeletons/main.tex` | `bfc41d8b2b5367a40ae9e8af52ac65eaa2b5f8d0` | 1390 | [ABSTRACT], ラベル一覧。過去アーカイブ §3 の逐語監査を参照 |
| 09 | `09_typed-fcp-fkp/main.tex` | `d48626fb007aa2698677abc0bc04aabf08d43f7d` | 1609 | [ABSTRACT], ラベル一覧 |
| 04 | `04_relative-factorization/main.tex` | `1dcbea674536873fcd66672f5da31453a3f7d6b5` | 3124 | [ABSTRACT] |
| 05 | `05_jalc-occurrence-descriptors/main.tex` | `622ce09b5b14fde185cf341725d397ea6bd47e5f` | 1461 | [ABSTRACT] |
| — | `07_observation-is-not-enough/` | — | 空 | 依頼どおり不使用 |
| 01 | `01_fixed-h-cfg/` | — | — | 参照のみ。今回の成果に数えない |

**範囲の正直な申告**：06 以外は要旨・ラベル・指定定理の局所確認が中心で、全証明の再監査はしていない。07/02-v5 については前回アーカイブ（`project2-research-archive/08-existing-theorems-competition/...FULL.md` §1–5）の逐語監査記録を二次的に利用した。

## 1. 各原稿の (i) 証明済み (ii) 移らない理由 (iii) 最小移送課題 (iv) 最接近先行研究 (v) 実験・反例

| ID | (i) 本当に証明済み（原稿の範囲） | (ii) ニューラルへ移らない理由 | (iii) 最小移送課題 | (iv) 最接近先行研究 | (v) 実験・反例設計 |
|---|---|---|---|---|---|
| 06 | X_{k,r}（位置別字母・交差骨格、|X|=k^r）で固定 fan-out-2 learner の slot/idx observer による exact cost 2r[1+r(k−1)] vs 2rk^r（`lem:index-rigidity` L1362, `prop:slot-upper` L1392）。rank-4 二値で 13 shape・576 unimodular nonlocking（`thm:rank4-complete-census` L5487、有限監査）。K10/K13 の crossing 8 順序で reach = Horn half-cube（12語）、noncrossing で全 cube（`thm:critical-matching-package` L2400, `prop:protected-horn-halfcubes` L4642, `prop:rank4-dihedral-split` L5560）| 対象は **固定再構成器** の exact reconstruction。正例のみ・有限支持で、MLE 次トークン学習とは目的関数が違う（POS-LM は最適解で未観測語に質量 0、`05` Prop. P0）。fan-out / trace は attention の何にも対応が証明されていない | 同一の 5 語訓練集合を物理順序だけ変えて提示したとき、未観測語のうち 06 非到達語が系統的に低く扱われるか（paired, D4 vs non-D4） | Chang et al. 2025/26 の coverage（Def 3.1–3.2）；Kuhlmann block-degree（前回 A.4） | **今回実施**: n-gram/Chang coverage/interval coverage との厳密比較（`code/a0–a2`）、小 Transformer/GRU の POS 実験 |
| 07 | R_{m,q}：最小安全 observer 像 qm、H^−/H^+ 比較不能・cost 差 4(m−1)(q−1)（`thm:R-separation` L803）、universal penalty（`cor:universal-penalty` L889）、X_{k,r} の CFG constructor 汎化ゼロ（`thm:X-cfg-no-generalization` L1218）| 単調性（`thm:monotonicity` L387）は「観測を捨てられない」固定 operator の性質。学習器が補助情報を無視できれば悪化は必然でない | 補助ラベル（観測）を (a) 強制ボトルネック (b) 無視可能入力として与えた小モデルの比較 | information bottleneck、shortcut learning | 今回は第一次選抜で評価のみ（実験なし） |
| 03 | χ(Γ_L) ≤ cmp_1 ≤ qcmp_1 ≤ |T_L|（`conf:prop:ladder` L805）、K_n={a^n,a^{n+2}} で 2<3<n+2<n+4（`conf:prop:strict-ladder-family` L822、証明 L830– を確認）、relational characterization（`alg:thm:relational-characterization` L1331）、三分法 ch∈{1,2,∞}（`global:thm:trichotomy` L2716）| cmp は「安全代入を保つ最小像」で REC（完全認識）ではない。有限モノイドサイズは隠れ次元でもパラメータ数でもない。実数ベクトルなら 1 次元で任意有限状態を符号化可能 | SUB 課題（共通文脈を持つ 2 断片の置換が正例を出ない）で、学習された隠れ状態の量子化像の数が cmp 側に寄るか qcmp/|T| 側に寄るか | coset tracking（arXiv:2609.29951, abstract only）、Fourier 機構（2607.07066） | 第一次選抜で評価のみ |
| 08 | typed-box、rectangular product capacity、VC_2 ≤ t_h（abstract）、`thm:observation-separation` L1803（固定 h_∘ で VC_2≤2 なのに set-driven exact は 5·2^n−1）、`thm:architecture-vc` L1840（VC は X_{k,r} の k^r vs 1+r(k−1) を検出しない）、direct one-sided PAC learner（anchor 数）| 観測は labelled full slice / anchor。通常の i.i.d. 点ラベル・次トークン予測とは違う。一般 proper PAC sufficiency は隔離済み | 同一入力分布・同一点ラベル予算で平均リスクと exact support recovery を分離する族 | Natarajan/Haussler 系の標準下界、coupon collector | 評価のみ |
| 02-v3 | typing の擬多様体境界 V⊆LG ⇔ 多項式特徴データ（`thm:pseudovariety-boundary` L774）、U1 typing の個別分類（`thm:isolated-letter` L961）、Ω(‖G‖τ_G) 下界 | 特徴標本の encoded length であって i.i.d. 標本数や訓練トークン数ではない。LG は擬多様体全体の境界 | 同じ認識能力・同程度の DFA で、正例のみの訓練長上限が rare witness 未満のとき識別不能となる対 | Yang et al. 2026（C-RASP=wpc(Z)、長さ汎化の表現論） | 評価のみ |
| 02-v4 | compendium；fan-out 2 境界は open（L95「remains open」）| 未解決問題をニューラル側の動機なしに再開しない | — | — | 対象外 |
| 02-v5 | S_R∈LECom ⇒ τ 多項式（`thm:main` L1054）、SL*LG=LECom（`thm:SLLG-LECom` L983）、LECom 外は**手法の限界**（`thm:limits` L1125） | 代表長 τ は正例特徴データの量で、長さ汎化の表現可能性ではない | LECom 内外の matched families での計数長さ汎化 | Yang et al.（wpc(Dy), R^ω 条件）| 評価のみ |
| 09 | kernel 下界（`thm:general-lower` L651）、M_n で context product O(n^2) vs kernel 指数（`thm:deletion` L708, `prop:untyped-frames` L940）、tagged/two-marks で total length も分離（`thm:tagged` L1349, `prop:two-marks` L1106）| presentation size は prompt 長でも ICL の問い合わせ数でもない。具体的 query protocol なしに同一視不可 | 同一 token 予算で context-query 型 vs exemplar 型の提示を比較する protocol の定義 | ICL demonstration selection、Clark/Yoshinaka | 評価のみ |
| 04 | UF ⇏ FRP（36 元商）、FRP ⊊ FSRP、PTLD 学習器 | relative prime を head/neuron と同一視する根拠なし | 抽出 trace の controller の最小性 | program induction | 足切り候補 |
| 05 | occurrence descriptor A_p^{m,n} の有限構造の正確な特徴付け | 記述子は文法 presentation に依存し機構を一意に同定しない | — | circuit extraction | 足切り候補 |

## 2. 06 の局所的な再監査（今回の実行）

- ancillary script を今回そのまま再実行可能な形で `code/ofet_audit_v32.py` に複製（内容同一）。`laminar_reach` を 13 shape × 24 順序 = 312 ケースで再計算し、原稿の数値（rows 9/12 は全順序で非 lock、rows 10/13 は D4 の 8 順序で 12 語、他は 16 語）を再現した（`results/a0_ngram_vs_laminar.json` の `n_lam` 列）。
- **原稿の文言との突き合わせ**: `prop:rank4-dihedral-split` の「Row 13 has a twofold coordinate-order stabilizer」と、今回の計算で row 13 の 24 順序のうち 8 順序が 12 語であることは整合（ラベル付き順序レベルで 16:8）。
- 依頼文の「K10: x0≤x1、K13: x1≤x2」は原稿 L4647–4656 と一致。抽象 critical matching {0,2},{1,3} は原稿 L4544–4550 の表で確認（K10: 0111↔1101 on {0,2}, 0010↔0111 on {1,3}; K13: 1011↔1110 on {1,3}, 0001↔1011 on {0,2}）。
- 06 の証明は rank-4 の主張について「proof sketch + appendix」構成で、今回は appendix の全行は読んでいない。数値は独立実装（下記 05 の Chang coverage 実装は 06 コードと独立）と ancillary の再実行で確認したにとどまる。

## 3. 絶対に混同しない事項（今回の確認）
1. 06/07 の分離は同一 language・同一 observer の**指定再構成器**の分離。任意学習器の分離ではない。
2. 02-v3 の下界は特徴標本の encoded length。
3. 02-v5 の LECom 外は所定装飾による回復の不可能性。
4. 03 の有限モノイドサイズは隠れ次元でない。cmp の安全性は REC と異なる。
5. 08 の PAC_n 一般 proper sufficiency は使わない。anchor 数と revealed labels を区別。
6. 09 の presentation size ≠ prompt 長。
