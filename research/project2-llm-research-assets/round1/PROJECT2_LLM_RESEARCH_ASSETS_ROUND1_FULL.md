# PROJECT2 — LLM research assets, Round 1 (FULL)

Integrated from the per-stage files on branch `project2/llm-research-assets-round1` (base main ac993f8). The per-stage files are canonical; this file concatenates them verbatim. Raw logs are referenced by path and SHA-256 in VERIFICATION.md.


---

<!-- FILE: README.md -->

# Project #2 — LLM track, Round 1: algebra and geometry of compositional generalization

**Verdict:** CONDITIONAL GO for route A only (実績 40 / 潜在 63 / 継続 48). See `13_FINAL_VERDICT.md`.

## Reading order
1. `13_FINAL_VERDICT.md` — verdict, scores, answer to the closing question
2. `05_PROOFS_AND_COUNTEREXAMPLES.md` — Thm A.1 (06 reach ⊆ Chang coverage), census comparison, overlap-chain witness, bigram counterexample
3. `08_RESULTS.md` — all numbers (pre-registered and exploratory, clearly separated)
4. `09_ADVERSARIAL_REVIEW.md`, `10_TRANSFER_AND_DESIGN.md`, `14_NEXT_PROMPT_OR_FREEZE.md`
5. Audits: `01_ASSET_AUDIT.md`, `02_LITERATURE_AUDIT.md`, `03_ROUTE_COMPARISON.md`; models `04_FORMAL_MODELS.md`; prereg `06_PREREG.md`; runs `07_EXPERIMENTS.md`
6. `PROJECT2_LLM_RESEARCH_ASSETS_ROUND1_FULL.md` — all of the above concatenated

## Reproduce (CPU, Python 3.13, numpy, torch ≥ 2.x)
```
cd code
python3 ofet_audit_v32.py                 # 06 ancillary census (unchanged copy)
python3 a0_ngram_vs_laminar.py            # n-gram supports vs 06 reach        -> results/a0_*.json
python3 a1_chang_coverage.py              # Chang coverage (positive transport) -> results/a1_*.json
python3 a2_interval_coverage.py           # interval-restricted coverage        -> results/a2_*.json
python3 a3_baseline_predictions.py        # prereg baseline predictions         -> results/a3_*.json
python3 a4_witness_paths.py               # explicit overlap-chain witness
# POS experiment (~40 min wall on 2 cores): see 07_EXPERIMENTS.md for the exact four commands
python3 analyze_pos.py                    # pre-registered analysis -> results/pos_analysis.json
python3 analyze_pos_exploratory.py; python3 analyze_pos_ahalf.py; python3 analyze_pos_paircov.py   # exploratory
python3 func_overlap_data.py              # FUNC class sizes; func_train.py for the pilot
```
Raw per-run outputs: `results/raw/*.jsonl` (JSON lines; no model weights stored). Pilot runs: `pilot/`.

---

<!-- FILE: 00_PROGRESS.md -->

# 00_PROGRESS — Project #2 LLM Track, Round 1

## 基本情報
- Repository: `growupkuriyama-hub/Papers` (clone: `https://github.com/growupkuriyama-hub/papers`)
- Base: `origin/main` = `ac993f8942c68b6fa0453e7b01e3bbcd0b44e1dc`（2026-12-05 19:2x JST 実測。依頼文の参考値と一致）
- Branch: `project2/llm-research-assets-round1`（新規。リモートに同名ブランチ無しを `git ls-remote` で確認）
- 作業ディレクトリ: `research/project2-llm-research-assets/round1/`
- main・既存ブランチ・`project2-research-archive/` は変更しない。

## 環境（実測）
- CPU: Intel Xeon, 2 vCPU；RAM 7 GiB；GPU なし（nvidia-smi 不在）；ディスク空き約 61 GB
- Python 3.13.18；numpy 2.5.3, scipy 1.18.1, pandas 3.0.5, networkx 3.7
- PyTorch: 開始時未導入。CPU 専用 index（download.pytorch.org）は proxy が 403 で拒否（迂回せず）。PyPI の torch 2.15.0（CUDA build）を導入し CPU で使用
- ネットワーク: agent proxy 経由。GitHub は session git proxy 経由で clone 成功（shallow, depth 1）。
- gh CLI: GH_TOKEN 無効（使用しない）。push は session git proxy 経由で成功（各 commit 後に `git ls-remote` で照合）。

## 実験予算（事前設定）
- CPU のみ。1 run あたり数分以内の小型 decoder-only Transformer（≤ 1e5 params）を想定。
- 全実験の合計壁時計予算: 約 3 時間以内を目安（セッション制約により変動）。
- 有料 API・クラウド GPU・大規模モデル取得はしない。

## 進捗ログ
| 時刻 (JST) | 段階 | 内容 | commit |
|---|---|---|---|
| 2026-12-05 19:3x | Stage 0 開始 | clone、branch 作成、環境記録 | (this commit) |
| 19:4x | Stage 0 | archive 管理ファイル・08 競争報告・06 本文の該当節を読む。n-gram/Chang/interval coverage の厳密比較 | ab66a12 |
| 20:1x | Stage 0–3 | 01 asset audit, 02 literature audit, 03 route comparison（A・C 選抜）, 04 formal models, 05 proofs | — |
| 20:3x | Stage 4 | **06_PREREG を実験前に commit** | 97cc261 |
| 20:3x–21:2x | Stage 4 | POS 2160 runs（tf/gru/tfw2）、FUNC pilot（記憶領域、confirmatory 未実施） | 8c8d975 |
| 21:3x | Stage 5 | 08–14、README、FULL、VERIFICATION、bundle/ZIP | (this and next commits) |

## 現在の課題
- FUNC-overlap at scale（GPU 必要）、Conjecture A.6、POS の triple 被覆統制。
- 取得できなかった資料：Tang et al. PLOS ONE 本文、Pruthi らのコード（ライセンス未確認のため取得せず）、Chang/Yang の PDF 後半（抽出上限）、Zhang & Li・Chen の本文（abstract のみ）。

---

<!-- FILE: 01_ASSET_AUDIT.md -->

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

---

<!-- FILE: 02_LITERATURE_AUDIT.md -->

# 02 — Literature audit（Stage 1）

取得状況ラベル：`[FULL TEXT]` `[PARTIAL]` `[ABSTRACT ONLY]` `[NOT RETRIEVED]`。取得は WebFetch（arXiv abs / PDF のテキスト抽出、要約モデル経由）。**PDF の頁番号は抽出テキストに出ないため、節・定義番号のみ記録**。要約モデル経由である以上、引用した定義は「抽出された文言」であり、原 PDF との逐語照合はしていない。

## 1. 最接近三本

### 1.1 Chang et al., *Characterizing Pattern Matching and Its Limits on Compositional Task Structures* — arXiv:2505.20278v3 (v3: 2026-03-02), ICLR 2026 `[PARTIAL]`（本文先頭〜Sec. F の途中まで、約 2/2 チャンク）
- **定義（Def. 3.1）** functional k-equivalence at index set I ⊊ [ℓ]: a, a′ ∈ X^{|I|} は (Sufficiency) k 個以上の相異なる I-co-occurrence を持ち、(Consistency) 全 I-co-occurrence {x,x′}（x_I=a, x′_I=a′, x_{[ℓ]∖I}=x′_{[ℓ]∖I}）で f(x)=f(x′)。
- **Def. 3.2** substitution graph: V = X^ℓ、x—x′ iff ある I で x_I ≡ x′_I かつ {x,x′} が I-co-occurrence 型（I の外で一致）。**Cover_k(D)** = D から到達可能な全入力。I は任意の部分集合（連続性の要求なし）。
- **Thm 6.1 / Cor. F.9** 2-hop（t = f2(f1(x1,x2),x3)、|X_i|=Θ(n)）で N ≳ n^{2.5−0.5/k}（polylog 無視）で coverage 内完全汎化、Cor. F.17 で k≥2 の tightness（Assumption F.6）。実測指数 2.26。
- **Sec. F の範囲**：I={1,2} に限定。path 長は有界化も変化もさせない。**重なる index set の連鎖、入力位置の配置（interleaving）は分析していない**（抽出テキストで確認できた範囲）。
- **実験**：GPT-2 系 (68M–1.5B)、Mamba；input 3 tokens、出力 1 token。
- **今回との関係**：我々の候補 A と同じ対象（組合せ汎化の可否を訓練集合の代入構造で予測）。**違う仮定**：Chang は任意 index set・任意文脈への代入を許す path closure。06 は (i) 二区間 trace、(ii) 観測文脈に anchor された unary 移動を子の変更より先に行う laminar 構成（`lem:unary-before-composition`）。**今回の正確な関係（05 §A）**：正例への移送で LReach ⊆ Env ⊆ Cover_1 を証明、rank-4 census 全 2672 unimodular 最小標本で Cover_1 = 全 cube、差はちょうど 06 の 576 nonlocking 標本。

### 1.2 Yang, Veseli, Barloy, Cadilhac, Krebs, Paperman, Straubing & Hahn, *Algebraic Decomposition Theory for Transformer Length Generalization* — arXiv:2608.13433v1 (2026-08-13) `[PARTIAL]`（前半 ~100k 字）
- **Thm 11**: L ∈ C-RASP ⇔ M(L) ∈ wpc(Z)（整数の wreath-product closure、typed monoid）。**Thm 14**: C-RASP ∩ REG = wpc(Dy)、R ⊆ C-RASP∩REG ⊆ R^ω ⊆ A ⊆ REG。**Thm 13**: M ∈ R^ω ⇔ aperiodic かつ各 R-class の冪等元 ≤1。**Thm 15**: 所属判定 poly(|M|)。
- **性格**：学習可能性（標本数）の定理ではなく、C-RASP 表現可能性＋既存の長さ汎化結果（Huang et al. 2025）＋固定精度 Transformer = C-RASP（Yang et al. 2025）の組合せ。データ量は 10K vs 100K の比較のみ（App. B.1.3、傾向不変）。
- **02-v3/v5/03 との関係**：対象は同じ「有限モノイドで言語を分類」だが、問いが違う（長さ汎化の表現可能性 vs 正例特徴データ量）。**wpc(Dy)/R^ω と LG/LECom の包含関係は今回実証していない**（`[NOT EXECUTED]`）。既知の関係：R^ω ⊆ A（非周期）だが LG は群を含む、よって LG ⊄ R^ω；逆に、R^ω の元 U_1（2 元半束）は LG 外。したがって両分類は**比較不能**（少なくとも U_1 と非自明群で）。これは定義からの直接帰結で新規性なし。

### 1.3 Pruthi, Yuan, D'Amour & Jensen, *Evaluating Compositional Generalization in Transformers: The Role of Composition Equivalence and Module Coverage* — arXiv:2611.13498v2 (2026-11-12) `[PARTIAL]`
- **Def. 3.2** composition equivalence over input subspace S；**Def. 3.3** δ_equiv = 訓練合成と同値類を共有する test 合成の割合；**Def. 3.4** module coverage shift D_pos（位置ごとの module 分布の KL 平均）と D_pair（隣接 module 対の KL）。
- 対象は **module の列**（sort/filter 等の関数合成）であって、一つの入力列の中の引数配置ではない。nanoGPT 3 層・6 head・d=120、100k 訓練。結果：等価性を除くと direct model の正答率が崩れ（uniform benchmark で 0%）、D_pos 増で単調低下。
- コード `KDL-umass/compositional-generalization-transformers`：**ライセンス記載を確認できず、今回は取得・実行していない** `[NOT RETRIEVED]`。
- **今回との関係**：我々の rank-4 課題の slot 値を module とみなすと、D_pos は座標置換で不変（位置平均）なので D4 順序効果を予測しない；D_pair は隣接対の分布なので順序依存で、**我々の bigram baseline と同型**（隣接対の未観測 = bigram support 外）。よって Pruthi 型の pairwise 尺度は 06 と同じ向きの順序効果を予測しうる（05 §A.5 の計算）。これは 06 の新規性にとって不利な事実として記録する。

## 2. 追加文献

| 文献 | 状態 | 要点 | 候補との関係 |
|---|---|---|---|
| Zhang & Li, *Tracking States or Tracking Cosets?* arXiv:2609.29951v1 (2026-09-24) | `[ABSTRACT ONLY]` | Transformer は走行積の商クラスを回復し一様推測。**標準 Transformer の census で回復された coset 分割は全て正規部分群由来**、パラメータ一致の RNN は非正規右剰余類の段階も通過 | 03 の cmp（relational、商でなくてよい）vs qcmp（商）に直接対応しうる：**Transformer=商型、RNN=非商の安全分割**という対比（候補 C の核） |
| Chen et al., *Multiplication Beyond Groups* arXiv:2607.07066v1 | `[ABSTRACT ONLY]` | 合成数法の乗法（非可逆）で局所的・階層的代数領域、領域内で群的 Fourier 機構 | 03 の非可逆モノイド側の実験候補 |
| Tang, Lake & Jazayeri, PLOS ONE 2026, doi:10.1371/journal.pone.0340088 | `[NOT RETRIEVED]` | — | 未読。主張しない |
| RASP/Tracr、RASP-L、Huang et al. 2025（C-RASP 長さ汎化） | `[NOT RETRIEVED]`（Yang 経由の言及のみ） | — | — |
| SCAN/COGS/CFQ、grokking、teaching dimension、causal abstraction | `[NOT RETRIEVED]` | 一般知識としてのみ言及 | 新規性判断に使わない |
| Takeuchi 2020、Malliaris 2025（08 の PAC_n 批判） | 08 原稿 abstract 経由のみ | 一般 proper sufficiency 隔離の根拠 | D 候補で使わない |
| Clark/Yoshinaka context/kernel 原典 | `[NOT RETRIEVED]`（09 原稿の引用経由） | — | F 候補 |

## 3. 候補ごとの最接近 3 研究と判定材料

| 候補 | 最接近 3 | 同じ対象？ | 同じ仮定？ | 既知の予測 / 新予測 | 何が既知なら NO-GO |
|---|---|---|---|---|---|
| A (06) | Chang 2505.20278; Pruthi 2611.13498 (D_pair); 位置 n-gram / Kuhlmann block-degree | 同じ（代入構造から未観測組合せの汎化を予測） | 違う：Chang は path・任意文脈・任意 I；06 は anchored laminar・二区間 | Chang：置換不変で順序効果なし。06：D4 順序でだけ失敗。**bigram/D_pair も D4 対称の順序効果を予測** | ニューラル側の順序効果が bigram で完全に説明される → 06 の追加説明力なし |
| B (07) | information bottleneck; shortcut learning; Chang の context-dependent representation | 部分的 | 違う（07 は固定 operator で観測を捨てられない） | 「観測の細分化で汎化が消える」は固定 operator の性質 | 学習可能な ignore 経路で効果が消えることが既知の bottleneck 論で説明 |
| C (03) | Zhang & Li 2609.29951; Chen 2607.07066; Myhill–Nerode/Krohn–Rhodes | 部分的（学習された抽象の代数） | 違う（03 は安全代入、彼らは走行積の追跡＝REC 寄り） | 新予測候補：Transformer の部分抽象は商（qcmp 側）、RNN は relational（cmp 側）も実現 | Zhang & Li の normal/non-normal の結論そのものの言い換えに留まる場合 |
| D (08) | 標準 PAC 下界；coupon collector；worst-group 文献 | 違う観測モデル | 違う | 平均 vs exact の分離は一般には既知 | 有限支持の標準下界に還元される |
| E (02) | Yang 2608.13433; Huang 2025; Hahn 系 | 違う問い（表現 vs データ量） | 違う | 両分類は比較不能（上記） | 表現可能性で全予測が出る |
| F (09) | ICL demonstration selection; active learning; Clark/Yoshinaka | 違う（presentation size） | — | — | query protocol を揃えると差が消える |

「似た論文があるから重要」「検索で見つからなかったから新規」という推論は用いない。上の「新予測候補」はいずれも `[UNVERIFIED NOVELTY]`。

---

<!-- FILE: 03_ROUTE_COMPARISON.md -->

# 03 — Route comparison and first-round selection（Stage 2–3）

採点は依頼書 §8 の 100 点尺度（重要性25／新規予測25／数学25／先行研究差15／実験10）。**この段階の点は第一次選抜用**で、最終点は `13_FINAL_VERDICT.md`。実績点は今回の作業のみ（既存論文の大きさは加点しない）。潜在点は「次の旗艦命題と独立検証が成功した場合」。

| ID | 1 未解決の問い | 2 異なる予測の余地 | 3 仮定の移送・難所 | 4 手元で反証実験可能か | 5 拡張経路 | M 段階（選抜時） | 実績/潜在/継続 |
|---|---|---|---|---|---|---|---|
| A (06) | 「どの未観測組合せに汎化するか」は Chang/Pruthi が扱う現役の問い | **有**：Chang coverage は置換不変（順序効果なし）、06 は D4 順序でだけ失敗（今回 312 ケースで厳密確認）。ただし bigram/D_pair も同じ向き（後述） | 難所：06 は正例・有限支持・固定 learner。POS-LM の MLE は未観測語に質量 0（05 Prop P0）なので移送は inductive bias の検定に限る | **可**（5 語訓練、1 run ≈1 s、CPU） | path 被覆 vs laminar 被覆の一般理論（overlap chain）→ FUNC 課題 | M2（橋渡し補題 Env ⊆ Cover、厳密比較） | 30 / 62 / 55 |
| B (07) | 表現粒度と再利用 | 弱：単調性は固定 operator の性質。学習器が観測を無視できれば成立しない | 難所：強制ボトルネックの定義 | 可（ただし設計コスト大） | 低 | M1 | 5 / 40 / 20 |
| C (03) | 学習された抽象は商か関係か（Zhang & Li が現役） | **有（候補）**：Zhang & Li の「Transformer の coset は常に正規（=商）、RNN は非正規段階も通過」を 03 の qcmp（商）/cmp（relational）の差として定式化できる可能性 | 難所：03 は安全代入（SUB）で、走行積追跡は REC。両者の橋渡しを定理として作る必要 | 部分的（群の走行積課題は CPU で可能だが本ラウンドの時間内では未実施） | 非正規剰余類・非可逆モノイドへの一般化 | M1 | 8 / 55 / 45 |
| D (08) | 平均精度と exact 汎化の分離 | 弱：一般には既知（worst-group、有限支持下界） | 観測モデルが anchor/slice | 可 | 中 | M1 | 5 / 35 / 15 |
| E (02-v3/v5) | 長さ汎化の代数 | 弱：Yang の分類と LG/LECom は比較不能（定義から即）だが、問いが違う（表現 vs データ量）ので**競合予測にならない** | 難所大 | 不可（本ラウンド） | 中 | M0–M1 | 3 / 35 / 15 |
| F (09) | ICL の提示形式 | 未確定：query protocol を揃える定義がない | 難所大 | 不可 | 中 | M1 | 3 / 35 / 15 |
| G (04) | 機構抽出 | 根拠なし | — | 不可 | 低 | M0 | 0 / 15 / 5（足切り） |
| H (05) | 回路抽出 | 根拠なし | — | 不可 | 低 | M0 | 0 / 15 / 5（足切り） |

## 最強の反例（各候補）
- A：**cyclic positional bigram support** が K13 の全 crossing 順序で 06 の reach と完全一致、K10 では 06 reach に含まれ、Horn 違反 4 語を同様に排除（`results/a0_ngram_vs_laminar.json`, `a4_witness_paths.txt`）。つまり「D4 順序でだけ失敗」という 06 の看板予測は、隣接対の未観測という自明な統計でも出る。06 固有の予測は「bigram が排除するが 06 が到達する語」（K10 identity で 1100, 1110；noncrossing 順序で 7–9 語）にしか残らない。
- B：学習可能な ignore 経路を持つ任意の学習器で単調性は崩れる（観測を足しても仮説クラスの最良は悪化しない）。
- C：03 の K_n 族は単項（1 文字）有限言語で、走行積課題とは別物。正規/非正規の区別は群論の既知事実の言い換えに留まる危険。
- D：平均 ε を固定し希少項目の質量を下げるだけの自明な分離。
- E：Yang は表現可能性、02 はデータ量。比較対象が違い同じ実験で識別できない。
- F：文脈 query 側に target 情報を無料で与えると差が自明化。

## 選抜
**集中する二方向：A（実験まで実施）と C（形式化と設計のみ、本ラウンドで実験未実施を許容）。**
- A を選ぶ理由：唯一、(1) 現役の最接近理論（Chang）と同じ対象で、(2) 厳密に異なる予測を今回計算で確定でき、(3) CPU で反証実験が回せる。ただし上記の bigram 反例により、新規性の余地は「06 reach が bigram を超えて説明力を持つか」に縮んだ。これを事前登録の主検定にする。
- C を選ぶ理由：Zhang & Li の経験的発見（Transformer=正規剰余類）が、03 の relational vs quotient という既存の厳密な区別に**名前以上の対応**を持つ可能性があり、A が失敗した場合の主候補。
- 落選：B（固定 operator 依存が本質）、D（既知への還元リスク大）、E（予測が競合しない）、F（protocol 未定義）、G/H（足切り）。AとBは X_{k,r} を共有するが、B の資産は R_{m,q} 側として別計上し二重計上しない。

---

<!-- FILE: 04_FORMAL_MODELS.md -->

# 04 — Formal models（選抜 2 方向 A・C）

## A. Data geometry: path coverage vs laminar reach

### A.1 対象
- 目標族 X_{k,r} = { w_x = a_{1,x_1}…a_{r,x_r} b_{1,x_1}…b_{r,x_r} : x ∈ [k]^r }（06 L1249–1262、位置別字母、交差骨格）。rank-4 二値（k=2, r=4）を主に扱う。
- 物理順序 π ∈ S_4：抽象座標 π(j) を物理スロット j に置く（`ofet_audit_v32.permute_vec`）。訓練集合 K^π。
- **座標の表記**：原稿の文字列表記 x_0x_1x_2x_3 は、スクリプトの bit (3,2,1,0) に対応（`results/a4_witness_paths.txt` で reach 集合から逆算して確認）。

### A.2 三つの「到達」演算子（すべて K ⊆ X_{k,r} → 部分集合 of [k]^r）
1. **LReach(K)**：06 の固定 fan-out-2 learner の正確な到達集合（`thm:laminar-trace-exact`、ancillary の `laminar_reach`）。
2. **Cover_k(K)**：Chang Def 3.1–3.2 の正例への移送。入力は長さ 2r の語、Consistency は正例のみなので空虚（f ≡ 1）。index set I は 2r 位置の任意部分集合。
3. **Cover^{(f)}_k(K)**：I を物理位置の ≤ f 個の極大区間の和に制限したもの（新定義、局所性の効果を分離するため）。
4. 対照：**Bi(K^π)**（BOS/EOS 付き 10 トークン語の bigram support、cyclic な隣接対＋端点）、Tri、位置 unigram。

### A.3 観測プロトコル
- **(POS)** 学習者は K^π の語のみを受け取る（各 5 語、反復提示）。損失は次トークン交差エントロピー。評価：全 16 有効語と 240 個の slot 不整合語の対数尤度（全列挙で正規化不要、語彙 18、長さ 10 固定）。**真の評価分布**は「X_{2,4} 上の一様分布」ではなく、*未観測有効語の順位付け*を inductive bias の指標とする。MLE 最適解は未観測語に 0 を与える（05 Prop P0）ので、汎化は目的関数の帰結ではない。
- **(FUNC-overlap)** 【定義のみ、本ラウンド未実施】入力 x ∈ [n]^ℓ、出力 f(x)。test 項目を (i) 単一代入で訓練 anchor から到達、(ii) 互いに素な並列代入で到達、(iii) **重なる index set の逐次連鎖でのみ到達**（Chang 被覆内・laminar 被覆外）、(iv) 被覆外、に層別し、(iii) の正答率が (i) 側か (iv) 側かで Chang path 被覆と laminar 被覆を識別する。POS とは観測（出力ラベルあり）が違うので別プロトコル。

### A.4 資源
- unique 訓練例 5、反復で総 update 数を固定（300 full-batch steps）。パラメータ数：TF 103,058、TF-window2 103,058、GRU 27,282（実測）。
- **禁止された同一視**：fan-out ≠ head 数、rank ≠ layer 数、trace ≠ attention 窓。window-2 attention は「局所性を強めた比較モデル」として使うだけで、fan-out 2 の実装ではない。

### A.5 旗艦候補命題（量化明示）
**(T-A′)** 任意の K ⊆ X_{k,r} について LReach(K) ⊆ Cover_1(K)（証明 05 Thm A.1）。差 Cover_1 ∖ LReach の各元は「重なり合う index set の逐次代入連鎖」を必要とする、という特徴付け（**未証明、05 Conj A.6**）。
**(H_A、ニューラル移送仮説)** 標準 Transformer に対し、未観測有効語の対数尤度は、cyclic bigram 対数尤度を統制した後も 06 到達性で上がる（05/06 で定義する item-level 回帰係数 β_reach > 0）。

## C. Algebraic abstractions: quotient vs relational（形式化のみ）

### C.1 課題の区別
- **(REC)** 語 w の全 suffix について L 所属を正しく返す状態 → 最小は Myhill–Nerode（右合同）、モノイド版は構文モノイド。
- **(SUB)** 共通の正文脈を持つ 2 断片の置換が L を出ない、を保証する抽象 h:Σ*→Q（03 の safety）。cmp_f(L) は Q の最小サイズ、qcmp_f は構文モノイドの商に限った最小。
- 群 G、部分群 H、L_H = {w : 積(w) ∈ H} について：最小 DFA の状態 = 右剰余類 H∖G（|G:H| 個）、構文モノイド = G/core_G(H)。**右剰余類分割が両側合同（モノイド商）になる ⇔ H 正規**（標準事実）。

### C.2 旗艦候補命題（未証明）
**(T-C′)** 並列プレフィックス（結合的集約）でしか状態を計算できない計算モデルが REC/SUB 課題で実現できる有限抽象は、構文モノイドの**商**（qcmp 側）に限られ、逐次更新モデル（RNN）は右合同・relational 抽象（cmp 側）も実現できる。Zhang & Li（2609.29951）の「Transformer で回復された剰余類分割は全て正規」の観察を、この区別の特殊例として説明する。
- 難所：Transformer は文字通りの結合的スキャンではない。「固定精度 Transformer = C-RASP」（Yang et al. 経由）など、計算モデルを固定したうえでの定理が必要。
- 最も危険な反例：(i) 一様 i.i.d. 入力で順序を見ない最良解が abelianization に収束する（Zhang & Li の別の結果）ため、正規性は**統計的理由**（順序非依存予測の最適性）でも説明できる；(ii) 03 の K_n 族は単項・可換で、商/関係のギャップが走行積課題に現れない（03 `group:thm:commutative-collapse` はアリティ方向の崩壊であり商/関係ギャップは残るが、学習課題としては周期 3 の計数器と打ち切り計数器の比較になる）。

### C.3 設計した実験（未実施 `[NOT EXECUTED]`）
S_3、H = 位数 2 の非正規部分群、課題 =「積の右剰余類 H·g を出力」。Transformer と GRU を同パラメータで訓練、隠れ状態を層ごとに量子化して (a) 右剰余類分割（3 クラス）、(b) 正規部分群 A_3 の剰余類（2 クラス）、(c) 完全状態（6）のどれに近いかを因果パッチで判定。予測（T-C′）：Transformer は (a) を内部状態として実現せず、(c) または出力層だけで (a) を作る；GRU は (a) を状態として実現。

---

<!-- FILE: 05_PROOFS_AND_COUNTEREXAMPLES.md -->

# 05 — Proofs and counterexamples

Labels: `[KNOWN]`, `[COROLLARY]`, `[PROVED IN THIS RUN]`, `[CONDITIONAL]`, `[COUNTEREXAMPLE]`, `[EXPERIMENT ONLY]`, `[CONJECTURE]`, `[FAILED ROUTE]`, `[UNVERIFIED NOVELTY]`. "Exhaustive computation" means exact integer/set computation (no floating point) by the cited script; it proves a finite statement but is not an independent proof of the manuscript's analytic theorems.

Notation. X_{k,r} as in 04 §A.1. A word w_x is identified with its 2r-position string; position A_j and B_j carry the index x_j. For a sample K ⊆ X_{k,r} we write K also for the corresponding index set ⊆ [k]^r.

## A. Route A (06 vs Chang coverage)

### Lemma A.0 (half-slot equivalences are trivial) `[PROVED IN THIS RUN]`
Let K ⊆ X_{k,r}, I ⊆ {A_1,…,B_r}, and let u,v ∈ K be an I-co-occurrence (u, v agree off I). If I contains exactly one position of slot j, then u and v carry the same index at that position.
*Proof.* The other position of slot j lies off I, so u and v agree there; since every word of X_{k,r} carries the same index at A_j and B_j, they agree at the included position too. ∎
*Consequence.* Every Chang edge applied to a valid word changes only complete slots, so Cover_k(K) ⊆ X_{k,r} (no invalid strings). Confirmed numerically: `invalid_in_cov = 0` in all 312 cases (`results/a1_chang_coverage.json`).

### Theorem A.1 (06 reach is contained in Chang coverage) `[PROVED IN THIS RUN]`
For every k, r ≥ 1 and every nonempty K ⊆ X_{k,r}: LReach(K) ⊆ Cover_1(K), where LReach is the set of words generated by the 06 fan-out-two learner under h_slot, and Cover_1 is Chang's coverage transported to positive data (04 §A.2).
*Proof.* By 06 `thm:hierarchical-envelope` (L1907), LReach(K) ⊆ {w : w|_P ∈ Env_K(P, u|_P)} for every u ∈ K. It suffices to show:
(★) for every two-interval mask M, filling α of M, γ ∈ Env_K(M, α), and every word x ∈ X_{k,r} (or any 2r-string) with x|_M = α, the string x[M ← γ] is connected to x in the k=1 substitution graph.
Induct on |M| following the recursive definition (06 L1890–1903). γ arises from some β ∼_{K,M} α by replacing β|_{M_t} with γ_t ∈ Env_K(M_t, β|_{M_t}) on pairwise disjoint proper submasks M_t.
(i) Each generating step α′ ↔_{K,M} β′ of ∼_{K,M} is witnessed by u′, v′ ∈ K with u′|_M = α′, v′|_M = β′ and u′|_{M^c} = v′|_{M^c}. This is exactly an M-co-occurrence of (α′, β′) in K; with k = 1 it makes α′ ≡_M β′, hence for every y with y|_M = α′ the edge y — y[M ← β′] exists (consistency is vacuous on positive data). Chaining these edges connects x to x[M ← β].
(ii) Starting from x[M ← β], apply the induction hypothesis to M_1 (proper, so |M_1| < |M|) with the current string, whose restriction to M_1 is β|_{M_1}: it is connected to the string with M_1 replaced by γ_1. Because the M_t are disjoint, the restriction to M_2 is still β|_{M_2}; continue. After s steps we reach x[M ← γ].
Taking M = P (full mask, complement empty) and x = u ∈ K gives Env_K(P, u|_P) ⊆ Cover_1(K). ∎
*Remark.* The proof uses only that envelope steps are witnessed by sample co-occurrences; it does not use fan-out two. The inclusion is therefore one-directional by construction: Chang's coverage is the unrestricted (path, any-context, any-index-set) closure of the same witnesses.

### Proposition A.2 (exact census comparison) `[PROVED IN THIS RUN — exhaustive computation]`
(a) Cover_k is equivariant under slot permutations and per-position token renamings (bit flips). Hence Cover_1(K^π) = π·Cover_1(K) for every π: **Chang coverage predicts no slot-order effect.** *(Immediate from Def. 3.1–3.2: no condition refers to the order of positions.)*
(b) For all 2672 unimodular minimum-cardinality samples of X_{2,4}, Cover_1(K) = {0,1}^4. *(Computed on the 13 shape representatives × 24 orders, `code/a1_chang_coverage.py`; every unimodular sample is the bit-flip image of one of these 312 by the 06 census structure, and Cover_1 is bit-flip equivariant.)*
(c) Consequently LReach(K) ⊊ Cover_1(K) holds exactly on the 576 nonlocking samples (06 `thm:rank4-complete-census`): rows 9, 12 in every order; rows 10, 13 exactly on the 8 D4 orders (crossing critical matching). On the other 2096 samples the two operators agree (both full cube).
*Reading.* The entire 06 rank-4 obstruction is invisible to Chang coverage. This is a **strict, order-specific disagreement between two closure operators on identical data**, which is the minimal requirement for a discriminating prediction (依頼書 定理A の最低条件). It is not yet a claim about neural networks.

### Proposition A.3 (interval locality alone does not explain 06) `[COUNTEREXAMPLE]` `[PROVED IN THIS RUN — exhaustive computation]`
Let Cover^{(2)}_1 restrict index sets to unions of ≤ 2 intervals of the 8 physical positions. Then LReach(K) ⊆ Cover^{(2)}_1(K) in all 312 cases, with equality in 250 and strict inclusion in 62 (`code/a2_interval_coverage.py`). In particular for K10 at identity order, Cover^{(2)}_1 = {0,1}^4 while LReach misses {1000, 1001, 1010, 1011} (paper notation).
*Explicit witness* (`results/a4_witness_paths.txt`; paper coordinates x_0…x_3):
- 0010 → 1110 by substituting (x_0,x_1): 00 ↦ 11, witnessed by the co-occurrence 0001 ~ 1101 (agree on x_2x_3 = 01). In physical positions this I = {A_{x0},A_{x1},B_{x0},B_{x1}} is two intervals.
- 1110 → 1000 by substituting (x_1,x_2): 11 ↦ 00, witnessed by 0111 ~ 0001 (agree on x_0 = 0, x_3 = 1). Also two intervals.
The second step reads the value x_1 = 1 that only the first step created; the two index sets **overlap but neither contains the other**. A laminar (06) derivation can only nest overlapping masks, and unary moves at a parent precede child moves (06 `lem:unary-before-composition`), so this chain is not realizable. Conclusion: the 06–Chang gap is a **path-vs-laminar composition** gap, not an index-locality gap.

### Definition A.4 (overlap chain) and Conjecture A.6 `[CONJECTURE]`
A Chang path x^0 → … → x^m with index sets I_1,…,I_m is *laminar* if the family {I_t} is laminar (any two are nested or disjoint) and, whenever I_s ⊋ I_t, step s precedes step t. **Conjecture A.6.** For K ⊆ X_{k,r} under h_slot, LReach(K) equals the set reachable from K by laminar paths whose index sets are two-interval and witnessed by K-co-occurrences. *(Unproved. The ⊆ direction needs the trace machinery of 06 Appendix; the ⊇ direction needs that every laminar path can be realized as a learner derivation with anchored parent states. Not checked computationally in this run.)*

### Proposition A.5 (the cyclic positional bigram reproduces the order effect) `[COUNTEREXAMPLE to the distinctiveness of 06]` `[PROVED IN THIS RUN — exhaustive computation]`
Let Bi(K^π) be the set of cube vectors whose BOS/EOS-padded 10-token word has every adjacent token pair occurring in some training word. Since tokens are position-specific, a pair constraint is a constraint on the two abstract coordinates placed at physically adjacent slots, plus the junction pair (last A-slot, first B-slot) and the trivial BOS/EOS pairs; the effective adjacency is the **4-cycle of the physical order**. Computation (`code/a0_ngram_vs_laminar.py`):
- Row 13 (K13), all 8 D4 orders: Bi = LReach exactly (12 words).
- Row 10 (K10), all 8 D4 orders: Bi ⊊ LReach (10 vs 12); the 4 Horn-violating words are excluded by both.
- Rows 10/13, all 16 non-D4 orders: Bi ⊊ LReach = cube (Bi has 7–9 words).
- Overall Bi = LReach in only 8 of 312 cases; Bi ⊆ LReach in 280 of 312 (fails for 8 orders of row 9 and all 24 orders of row 12, where 06 excludes words that Bi admits).
*Reading.* D4 is precisely the symmetry group of the cyclic adjacency of the physical order; in crossing (D4) orders the protected pair (x_0,x_1) for K10, (x_1,x_2) for K13 is physically adjacent in that 4-cycle and its unseen pattern (1,0) is excluded by the bigram statistic. **Hence the 06 headline prediction "nonlocking exactly in the D4 orders" is co-predicted by a trivial adjacent-pair statistic** (and by Pruthi's D_pair, which measures the same adjacent-pair shift). What remains distinctively 06 are the words that Bi excludes but 06 reaches. These are the target of the pre-registered primary test.

### Proposition P0 (positive-only MLE gives no generalization) `[KNOWN]`
For finite K and any model class containing the empirical distribution p̂_K over complete strings (in particular any AR family able to fit every seen conditional), the maximum-likelihood solution assigns probability 0 to every string outside K. Hence any mass a trained POS-LM puts on unseen valid words is a property of the inductive bias and optimization (finite steps, weight decay, architecture), not a consequence of the data. *(Standard: KL(p̂_K‖q) is minimized uniquely at q = p̂_K.)* The POS experiment therefore tests **ranking among unseen words**, not absolute coverage.

### Failed / not attempted in this run
- Extension of Prop A.2(c) to arbitrary r with conventional measures fixed: `[NOT EXECUTED]`. The obvious product construction (rank-4 block × free coordinates) changes Cover only by products, but adjacency across blocks makes the bigram coincidence of Prop A.5 depend on the block layout; not analyzed.
- Proof of Conjecture A.6: `[CONJECTURE]`.

## C. Route C (quotient vs relational abstractions)

### Proposition C.1 `[KNOWN]`
For a finite group G and subgroup H, let L_H = {w ∈ G^* : product(w) ∈ H}. The minimal DFA of L_H has |G:H| states (right cosets), the syntactic monoid is G/core_G(H), and the right-coset partition is a two-sided congruence iff H ⊴ G. *(Standard: Myhill–Nerode for the permutation action of G on H∖G.)*

### Remark C.2 (relation to 03) `[UNVERIFIED NOVELTY]`
03's qcmp restricts compressions to quotients of the syntactic monoid; cmp allows any monoid morphism with the safety property (e.g., K_n = {a^n, a^{n+2}} has cmp_f = 3 via a period-3 counter that does not factor through T_{K_n}, while qcmp_f = n+2; 03 `conf:prop:strict-ladder-family`, proof L830–). The Zhang & Li observation (Transformers recover only normal-subgroup coset partitions) is an instance of "quotient-only" behaviour for REC-type tasks. **No theorem connecting a neural computation model to the quotient/relational distinction was proved in this run** `[FAILED ROUTE in this round: not attempted beyond formalization]`.

---

<!-- FILE: 06_PREREG.md -->

# 06 — Pre-registration (POS experiment, route A)

**Fixed and committed before any confirmatory run.** Commit SHA of this file is recorded in `00_PROGRESS.md`.

## Pilot disclosure
`pilot/timing_{tf,tfw2,gru}.jsonl`: one seed, row 10, orders 0123 and 0132, 300 steps, run only to measure wall time (≈1 s/run). The printed per-word log-probs were seen but not analyzed; no setting was changed after seeing them. Pilot runs are excluded from all analyses.

## Design
- Code: `code/pos_lm.py` (this commit). Data: K^π for rows {1, 8, 9, 10, 12, 13} of 06 `thm:rank4-complete-census` (rows 1, 8 = all-lock controls; 9, 12 = all-order failures; 10, 13 = D4 mixed), all 24 slot orders, seeds 0–4.
- Architectures: `tf` (primary; 2 layers, d=64, 4 heads, FF 256, pre-LN, learned absolute positions, global causal attention, 103,058 params), `gru` (1 layer, d=64, 27,282 params), `tfw2` (as tf, causal window = 2 previous tokens).
- Training: AdamW lr 1e-3, weight decay 0.01, full batch of the 5 words, 300 steps, no dropout, no early stopping. Checkpoints 100 (secondary) and 300 (primary). Same recipe for every condition; nothing tuned.
- Scoring: full-string log-prob (9 predicted tokens incl. EOS) of all 16 valid words; A-half and B-half parts; mean and max over 240 invalid (A/B-mismatched) words.
- Unit structure: run = (arch, row, order, seed). Orders are not independent tasks (D4/S4 related); **inference clusters on (row, seed)**.

## Predictors (all computed before neural runs; `results/a3_baseline_predictions.json`, `a0`, `a1`)
- reach06(w) ∈ {0,1}: w ∈ LReach(K^π).
- lp_bi(w): add-0.1 smoothed bigram LM log-prob on the 10-token word (fit on K^π).
- Chang Cover_1 = full cube everywhere ⇒ constant (no prediction).

## Hypotheses and predictions
- **H_A (06 transfer), primary.** Arch `tf`, checkpoint 300, rows {9,10,12,13}, items = 11 unseen valid words per run. Within each run center the neural log-prob y and lp_bi (subtract the run mean over its 11 items); standardize centered lp_bi over the pooled data. OLS y_c ~ β_reach·reach06_c + β_bi·lp_bi_c (reach06 also run-centered). **Prediction: β_reach > 0.** Inference: cluster bootstrap over the 20 (row, seed) clusters, 4000 resamples, percentile 95% CI. Supported iff CI lower bound > 0.
- Competing predictions: bigram-only ⇒ β_reach = 0; Chang coverage ⇒ no reach effect and no order effect; unigram ⇒ no order effect.
- **S1.** Rows 10, 13: Δ(run) = mean y over the 4 Horn-violating unseen words − mean y over the other 7 unseen; D = mean_{D4 orders} Δ − mean_{non-D4 orders} Δ per (row, seed). Baseline predictions of D (`a3`): bigram(α=0.1) −3.75 / −1.37, trigram −0.46 / +0.17, unigram 0, laminar indicator −1. Report mean D with bootstrap CI over the 10 (row, seed) units. **Not discriminating between 06 and bigram by itself** (05 Prop A.5).
- **S2.** H_A regression repeated for `gru`, `tfw2`, and checkpoint 100.
- **S3. Discriminating items.** In rows 9,10,12,13, classify unseen words: (a) 06-reach ∧ Bi-excluded, (b) 06-unreach ∧ Bi-excluded, (c) 06-unreach ∧ Bi-admitted (row 9/12 only), (d) 06-reach ∧ Bi-admitted. Report mean centered y per class. 06 predicts (a) > (b) and (d) > (c); bigram support predicts (a) ≈ (b) and (c) ≈ (d) beyond graded lp_bi.
- **S4. Sanity.** Invalid mean lp < unseen valid mean lp; B-half lp of unseen valid words (copy generalization); training loss.

## Exclusions and failures
No run is excluded. A run with training loss > 0.25 at step 300 is counted and reported as non-converged (the empirical optimum is ln 5/9 ≈ 0.179 per token).

## Budget
6 rows × 24 orders × 5 seeds × 3 archs = 2160 runs, ≈ 1 s each, 2 processes in parallel. Hard cap 90 min wall; if exceeded, `tfw2` is dropped first and reported as not executed.

## Interpretation rules (fixed)
- β_reach > 0 (CI excludes 0): the 06 laminar reach carries information about the Transformer's inductive bias beyond the adjacent-pair statistic, within this POS setting only. This would be `[EXPERIMENT ONLY]` support, not a mechanism.
- CI includes 0 or β_reach < 0: H_A not supported; the 06 order effect, if present in S1, is attributed to adjacent-pair statistics. This would falsify the *transfer hypothesis*, not 06's theorems.
- Nothing here licenses claims about large LLMs.

---

<!-- FILE: 07_EXPERIMENTS.md -->

# 07 — Experiments (conditions, commands, data)

## Environment (measured)
CPU only (Intel Xeon, 2 vCPU, 7 GiB RAM, no GPU). Python 3.13.18; PyTorch 2.15.0 (PyPI wheel, CUDA build run on CPU; the CPU-only index `download.pytorch.org` was blocked by the session proxy — 403 — and was not circumvented); numpy 2.5.3. `torch.set_num_threads(1)`, two processes in parallel. PyTorch CPU kernels are not guaranteed bit-reproducible across machines; seeds fix data order and initialization.

## E-POS (route A, confirmatory; prereg `06_PREREG.md`, commit 97cc261)
- Code: `code/pos_lm.py`; analysis `code/analyze_pos.py`; non-neural predictors `code/a0_ngram_vs_laminar.py`, `a1_chang_coverage.py`, `a3_baseline_predictions.py`.
- Commands (exactly as run):
  ```
  python3 pos_lm.py --arch tf   --rows 1,8,9,10,12,13 --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_tf.jsonl
  python3 pos_lm.py --arch tfw2 --rows 9,10,12,13      --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_tfw2.jsonl
  python3 pos_lm.py --arch gru  --rows 1,8,9,10,12,13 --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_gru.jsonl
  python3 pos_lm.py --arch tfw2 --rows 1,8             --seeds 0-4 --steps 300 --ckpts 100,300 --out ../results/raw/pos_tfw2_ctrl.jsonl
  python3 analyze_pos.py
  ```
- Data: 5 training words per run (06 shapes, all 24 slot orders); unique examples 5, 300 full-batch updates (1500 example presentations). Train/test: train = K^π, test = the 11 unseen valid words (scored) + 240 invalid words (scored); no validation set is used for any decision (fixed step count).
- Leakage check: by construction test words are exactly the cube vectors not in K^π (asserted in `a3`).
- Counterbalancing: letters are position-specific and embeddings randomly initialized per seed, so no token ID carries an index meaning across positions; bit-flip symmetry is not separately counterbalanced (06 bit flips are learner symmetries; for neural nets they are relabelings of randomly initialized embeddings).

## E-FUNC (route A, second protocol) — pilot only, confirmatory run NOT EXECUTED
- Code: `code/func_overlap_data.py` (exact Chang coverage on group-product data with index sets {1,2},{2,3}; secondary all proper I), `code/func_train.py`.
- Purpose: test path-only (alternating overlap chain) items vs laminar-covered items with real training sets.
- Pilot (`pilot/func_pilot.jsonl`, seed 99, 2-layer TF d=128, AdamW lr 1e-3 wd 0.1, batch 256, 3000 steps):

| group | train | test acc | acc L | acc P | acc U | chance |
|---|---:|---:|---:|---:|---:|---:|
| A5, 2% | 4320 | 0.011 | 0.015 (n=48,595) | 0.009 (109,576) | 0.012 (53,509) | 0.017 |
| S4, 10% | 1382 | 0.014 | 0.014 (11,892) | 0.008 (376) | 0.011 (174) | 0.042 |
| S4, 8% | 1105 | 0.017 | 0.018 (10,597) | 0.006 (1,627) | 0.038 (495) | 0.042 |

  Train accuracy 1.0 in all three: pure memorization; no class generalizes above chance, so the L/P/U contrast is undefined at this scale. **Decision (made from the pilot, disclosed):** no confirmatory FUNC run in this round. Under Chang's own scaling (N ≳ n^{2.26} for 2-hop with large models and long training) the informative regime needs larger data/longer training than the CPU budget allows. Class sizes vs density are in the `func_overlap_data.py` printout (e.g. A5 2%: L 48,005 / P 110,981 / U 52,694 restricted).

---

<!-- FILE: 08_RESULTS.md -->

# 08 — Results (all conditions, including negative results)

Artificial data only (X_{2,4}, 5-word training sets; group-product pilot). Nothing here is a claim about large pretrained LLMs.

## R1. Non-neural, exact (route A) — see 05 for statements
| Comparison on the 312 (shape × order) cases | Result | File |
|---|---|---|
| 06 LReach reproduced from ancillary script | rows 9/12 fail in all orders; rows 10/13 fail exactly in the 8 D4 orders (12 words); others 16 | `a0_ngram_vs_laminar.json` |
| Chang Cover_1 (positive transport) | = full cube in all 312 ⇒ all 2672 unimodular samples; LReach ⊆ Cover_1 always; differ exactly on the 576 nonlocking samples | `a1_chang_coverage.json` |
| Interval-restricted Cover^{(2)}_1 | ⊇ LReach in all; equal in 250, strict in 62 | `a2_interval_coverage.json` |
| Cyclic bigram support Bi | Bi = LReach in 8 (row 13 D4); Bi ⊆ LReach in 280; Horn-violating words of rows 10/13 excluded by Bi in all D4 orders | `a0`, `a4_witness_paths.txt` |
| Baseline predictions of the crossing contrast D (rows 10 / 13) | bigram α=.1: −3.75 / −1.37; trigram: −0.46 / +0.17; unigram 0; Chang 0 | `a3_baseline_predictions.json` |

## R2. POS neural experiment (pre-registered, `06_PREREG.md` @ 97cc261)
2160 runs: tf 720, gru 720, tfw2 720 (480 critical rows + 240 control rows). Total CPU time ≈ 883 s (tf) + 625 s (gru) + 690 s (tfw2). **No non-converged run at step 300** (all train loss ≈ 0.183–0.192 vs optimum 0.179).

### R2.1 Primary H_A (rows 9,10,12,13; 11 unseen valid words per run; 20 (row,seed) clusters; full-string log-prob; checkpoint 300)
| arch | β_reach (nats) | 95% cluster-bootstrap CI | R² bigram only | R² bigram+reach | prereg verdict |
|---|---:|---|---:|---:|---|
| **tf (primary)** | **2.84** | **[1.93, 3.58]** | 0.724 | 0.743 | **supported** |
| gru | 3.34 | [2.56, 3.86] | 0.655 | 0.689 | supported (secondary) |
| tfw2 | 7.22 | [5.44, 8.56] | 0.383 | 0.463 | supported (secondary) |
Checkpoint 100: tf 2.27 [1.56, 2.85], gru 1.81 [1.33, 2.19], tfw2 5.44 [4.00, 6.50].

### R2.2 S1 crossing contrast D (rows 10, 13; 10 (row,seed) units)
| arch | mean D | 95% CI | D row 10 | D row 13 | units with D<0 |
|---|---:|---|---:|---:|---:|
| tf | −1.45 | [−3.66, 0.71] | −4.82 | **+1.92** | 5/10 |
| gru | −1.36 | [−1.87, −0.83] | −2.11 | −0.61 | 10/10 |
| tfw2 | −1.82 | [−3.52, −0.11] | −4.41 | +0.77 | 6/10 |
For the Transformer the crossing contrast is **not significant and reverses sign on K13**, the shape where the bigram support coincides exactly with 06's reach.

### R2.3 S3 discriminating classes (mean run-centred log-prob, tf ckpt 300)
(a) 06-reach ∧ Bi-excluded −2.28 (n=1800); (b) 06-unreach ∧ Bi-excluded −7.19 (n=1160); (c) 06-unreach ∧ Bi-admitted +2.32 (n=280); (d) 06-reach ∧ Bi-admitted +5.78 (n=2040). Ordering a>b and d>c as 06 predicts; same ordering for gru and tfw2 except tfw2 c (−4.64) < a (−0.55).

### R2.4 S4 sanity
| arch | seen | unseen valid | invalid (mean) | B-half lp of unseen valid | unseen B-half with p>0.5 |
|---|---:|---:|---:|---:|---:|
| tf | −1.65 | −16.80 | −21.94 | −5.72 | 26.2% |
| gru | −1.73 | −15.90 | **−15.54** | −6.96 | 0.8% |
| tfw2 | −1.65 | −28.44 | **−22.81** | −17.34 | 0.0% |
Only the global Transformer ranks unseen valid words above slot-mismatched invalid words on average and partially generalizes the A→B copy. **GRU and window-2 attention never learned the copy relation for unseen prefixes** (window 2 cannot reach a_j from b_j, distance 4). Their full-string "06 effects" therefore are not effects on slot-consistent language generalization.

## R3. Exploratory (post hoc; NOT pre-registered) — robustness
- Adding trigram lp, min Hamming distance to K, #distance-1 neighbours, AR deviation depth: pooled tf β_reach = 2.80 [2.03, 3.47]; gru 3.41; tfw2 7.02 (`pos_exploratory.json`).
- **Within-shape design (rows 10/13 only: the abstract sample is fixed and only slot order changes reachability):** full-string tf β_reach with bigram control 0.24 [−0.31, 0.75]; with all controls 1.07 [0.26, 1.75] but R² gain 0.806→0.807.
- **A-half only (combination generalization before copying), bigram-of-A-half control** (`pos_ahalf_exploratory.json`):
| arch | pooled β | within-shape β |
|---|---|---|
| tf | 1.49 [1.01, 1.82] | **−0.05 [−0.22, 0.12]** |
| gru | 1.65 [1.36, 1.83] | 0.67 [0.52, 0.82] |
| tfw2 | 1.61 [1.13, 1.93] | 0.08 [−0.00, 0.16] |
- Adding all-pairs value-pattern coverage (pairmiss, an order-free tuple-coverage measure) to the A-half model: tf β_reach 1.10 [0.57, 1.53]; gru 1.23 [0.89, 1.49]; tfw2 1.20 [0.66, 1.64] (`pos_paircov_exploratory.json`).

**Reading.** In these rows every unseen word is Chang-covered (R1), so 06-unreachable words are exactly "path-only" items. Across shapes (pooled), path-only items get lower A-half probability than laminar-reachable items even after bigram and pairwise-coverage controls. But **the slot-order manipulation that is 06's signature has no effect on the global Transformer's A-half generalization**; where an order effect appears in full strings, it is explained by the cyclic adjacency (junction) and the failure to copy.

## R4. FUNC pilot (route A, second protocol)
Memorization regime in all three pilots (test accuracy ≤ chance in every coverage class). Confirmatory run not executed; see `07_EXPERIMENTS.md`.

## R5. Route C
No experiment executed.

## Corrections log
- `a3` first version assumed paper coordinate x_i = bit i; assertion failed; corrected to x_i = bit (3−i) by matching reach sets before any neural run (commit ab66a12→97cc261 history).
- 05 Prop A.5 first draft said "Bi ⊆ LReach in 296/312"; recomputed 280/312 before commit 97cc261.
- `analyze_pos.py` S1 divided by zero on partial data (no results affected).

---

<!-- FILE: 09_ADVERSARIAL_REVIEW.md -->

# 09 — Adversarial review (self-review in the same session; NOT independent review)

## On Theorem A.1 (LReach ⊆ Env ⊆ Cover_1)
- *Quantifiers.* Holds for every K ⊆ X_{k,r} because it rests on 06 `thm:hierarchical-envelope`, which this run did not re-prove. If that theorem has a gap, A.1 inherits it. The step-(i) argument also needs Chang's equivalence to be applicable in *any* context; on positive data the Consistency clause is vacuous, so this is fine, but on FUNC data with outputs it is not automatic — A.1 is a positive-data statement only.
- *Triviality risk.* The inclusion is close to "a restricted closure is contained in the unrestricted closure of the same witnesses". The non-trivial content is the strictness pattern (A.2c) and the identification of *why* it is strict (A.3: overlap chains), not A.1 itself. Score accordingly.

## On Prop A.2 (Chang predicts no order effect)
- Chang's coverage was defined for FUNC tasks with outputs; the positive transport (f ≡ 1) is ours. A reader could object that Chang never intended coverage for positive-only LMs. Agreed: the comparison is between closure operators, and the neural POS test is an inductive-bias test that neither theory strictly addresses.

## On Prop A.5 (bigram co-prediction)
- This is the strongest objection to route A and it came from our own computation. The D4 symmetry of 06's order effect is exactly the symmetry of cyclic adjacency; the bigram support reproduces K13's reach and contains K10's obstruction. Any "06 order effect" observed in a network is therefore not evidence for laminarity unless bigram is controlled. The prereg did this; the within-shape exploratory analyses show the order effect does not survive in the global Transformer's A-half.

## On the POS experiment
- *Prediction selection.* Primary test fixed before runs; exploratory analyses are labelled and were chosen after seeing the primary result (the A-half and pairmiss analyses were motivated by the S4 sanity failure and by the brief's list of competitors). They could be a garden of forking paths; their role here is to *weaken* the primary claim, not to strengthen it.
- *What does the significant β_reach measure?* In the pooled design reach06 varies mostly *between shapes* (rows 9/12 vs 10/13). A shape-level property correlated with 06 unreachability but not with bigram/pairmiss/Hamming (e.g., higher-order tuple coverage, affine geometry of K) could explain it. Not ruled out. A triple-coverage control was not run.
- *Seed dependence.* 5 seeds × 4 rows = 20 clusters; CIs are cluster-bootstrap percentile intervals; orders within a cluster are treated as dependent. Adequate for an initial M4 check, not for strong claims.
- *Shortcut.* GRU/window models fail the copy sanity check, so their larger effects are not about the target language. Only tf is interpretable, and it is the one with the weakest order effect.
- *Leakage.* None possible (test = complement of 5 training words); verified by assertion.
- *Scale.* 5 training strings is an extreme inductive-bias probe. Prop P0: an MLE learner gives no mass to unseen words at all; everything measured is bias of an under-trained model. Generalization to realistic training regimes is unknown.

## On the FUNC pilot
- Decision not to run confirmatory FUNC was taken after seeing the pilot. Disclosed. The pilot cannot say anything about P vs L.

## Absorption by prior work
- Chang: our refinement (laminar vs path) is not in their analysis as far as the retrieved text shows (Sec. F fixes I={1,2}, path length unanalyzed). `[UNVERIFIED NOVELTY]` — the full appendix beyond the retrieved span, and follow-up works, were not checked.
- Pruthi: D_pair is an adjacent-pair statistic and would co-predict the order effect like our bigram control. Their benchmark was not run.
- Kuhlmann block-degree (archived A.4): the ordered-scheduling layer of 06 is block-degree; we did not use it here.

## Verdict of the review
The defensible claims are: (1) A.1–A.3 as exact statements on positive data; (2) A.5 as a counterexample to 06's distinctiveness for the order effect; (3) a pre-registered positive H_A in a 5-string POS probe, which exploratory analysis attributes to between-shape differences rather than to slot-order laminarity in the global Transformer. Any wording stronger than this would be overclaiming.

---

<!-- FILE: 10_TRANSFER_AND_DESIGN.md -->

# 10 — Transfer to LLM research, scope, and next experiment

## 何が LLM 研究者にとって使えるか（現時点、範囲を限定して）
1. **Coverage の精密化の候補（数学）**：Chang らの coverage は「任意の index set を任意の文脈で、任意の順に代入する path 閉包」。06 の再構成器は同じ証拠から「入れ子（laminar）な代入だけ」を許す。正例上で LReach ⊆ Cover_1 が一般に成り立ち（Thm A.1）、差は**重なり合う index set の逐次連鎖**を要する項目に限られる（Prop A.3 の明示的証拠）。これは「coverage 内の未観測組合せのうち、どれが実際に難しいか」を予測する候補規則になる。
2. **評価設計上の注意（実務）**：入力中の引数の物理配置を変える実験では、隣接対の統計（bigram support、Pruthi の D_pair）がそれだけで D4 型の順序効果を生む（Prop A.5）。配置効果を「構造的」と主張するには隣接対統計の統制が必須。
3. **ニューラル側の観察（toy、探索的含む）**：5 語の正例 LM では、Chang で被覆されるが laminar 到達不能な語が、bigram・ペア被覆を統制しても低く評価された（形の間の比較）。しかし**スロット順序だけを変える操作では、global-attention Transformer の組合せ部分（A-half）に効果はゼロ**。06 の「交差配置が汎化を妨げる」は、この Transformer には移らなかった。

## 移らないもの（明示）
- fan-out・trace・observer を attention head・層・隠れ次元と対応づける根拠はない（今回も使っていない）。
- 06 の exact reconstruction は正例・有限支持。MLE LM は未観測語に質量を与えない（Prop P0）ので、POS の結果は inductive bias の測定であって 06 の定理の検証ではない。
- 5 語という極端な小データの結果を、通常規模の学習に一般化しない。

## 次の一つの実験（決定的にするもの）
**FUNC-overlap at scale.** 3 項の群積 y = x1x2x3（非可換群、結合法則により {1,2}, {2,3} に真の機能同値が生じる）。訓練密度を Chang の 2-hop scaling で in-domain 汎化が起こる範囲（n^{2.26} 程度以上）に置きつつ、test を L（単一 index set で到達）/ P（交互の重なり連鎖でのみ到達＝Chang 被覆・laminar 非被覆）/ U（非被覆）に層別。統計量 Q = (acc_P − acc_U)/(acc_L − acc_U)。**Chang 予測 Q≈1、laminar 予測 Q≈0。** 事前登録の判定：Q の 95% CI が 0.5 未満なら laminar 支持、0.5 超なら Chang 支持。コードは `code/func_overlap_data.py`, `code/func_train.py` が既にあり、CPU pilot は記憶領域に留まった（全クラス chance）。必要資源：GPU、または CPU で 10^5 step 級の学習。

## 次の一つの数学命題
**Conjecture A.6（laminar characterization）**：K ⊆ X_{k,r}、h_slot のもとで LReach(K) = K から二区間・K-witnessed・laminar（入れ子か素、親が先）な代入 path で到達できる集合。⊆ は 06 の trace 系から、⊇ は laminar path を anchored learner 導出に実現する構成から。これが成り立てば「Chang coverage − laminar coverage」が正確に記述され、FUNC 版の定義（出力付きでの laminar coverage）への移植が自然になる。

---

<!-- FILE: 11_OPEN_MATH_PROBLEMS.md -->

# 11 — Open mathematical problems (TCS assets)

| # | Problem | Source | Status |
|---|---|---|---|
| O1 | Conjecture A.6: LReach = laminar two-interval witnessed path closure on X_{k,r} | 05 Def A.4 | open; not even checked computationally on the 312 cases (next cheap step: implement laminar-path closure and compare) |
| O2 | Characterize Cover_1(K) ∖ LReach(K) for general k, r; is every element reachable by an overlap chain of length 2? | 05 Prop A.3 (all K10 witnesses have length 2–3) | open |
| O3 | Extend the 06 vs Chang separation to arbitrary r with conventional measures (positional marginals, adjacent pairs, pairwise tuple coverage, affine rank) held fixed; avoid the bigram co-prediction of Prop A.5 (e.g., by making protected pairs physically non-adjacent in every order with a non-cyclic encoding) | 05 Prop A.5 | open; the obvious product construction not analyzed |
| O4 | A FUNC-task definition of laminar coverage (with outputs and Consistency) and the analogue of Thm A.1 | 04 §A.3 | open |
| O5 | Route C: a theorem that a fixed computation model (e.g. C-RASP / associative prefix aggregation) realizes only syntactic-monoid quotients as internal abstractions, versus right congruences for sequential models | 04 §C.2 | open, formulation only |
| O6 | Archived items unchanged (RS∩CFL A5′, fan-out-2 boundary, 03 height-one boundary, 09 converse gap) | `project2-research-archive/MATH_BACKLOG.md` | untouched this round |

---

<!-- FILE: 12_NOVELTY_LEDGER.md -->

# 12 — Novelty ledger

| Item | Label | Closest prior | What is unverified |
|---|---|---|---|
| Thm A.1 LReach ⊆ Env ⊆ Cover_1 | `[PROVED IN THIS RUN]` | Chang Def 3.2; 06 thm:hierarchical-envelope | relies on 06 envelope theorem (not re-proved); positive data only |
| Prop A.2 census: Cover_1 = cube on all 2672 unimodular min samples; gap = 06's 576 | `[PROVED IN THIS RUN — exhaustive]` | 06 census | independent re-implementation of LReach not done (ancillary script reused); Cover implemented independently |
| Prop A.3 interval locality insufficient; overlap-chain witness | `[COUNTEREXAMPLE]` | — | whether every gap element needs an overlap chain (O2) |
| Prop A.5 cyclic bigram co-predicts D4 effect | `[COUNTEREXAMPLE]` against 06 distinctiveness | Pruthi D_pair | — |
| Path vs laminar coverage as a predictor of neural generalization | `[UNVERIFIED NOVELTY]` `[CONJECTURE]` | Chang (path length / overlap not analyzed in retrieved text) | full Chang appendix, citing works, other coverage refinements not searched exhaustively |
| POS H_A supported (tf β=2.84) | `[EXPERIMENT ONLY]` | — | toy scale; between-shape confounds (09) |
| Within-shape A-half null for tf | `[EXPERIMENT ONLY]` (exploratory) | — | — |
| Route C quotient/relational reading of Zhang & Li | `[UNVERIFIED NOVELTY]` | Zhang & Li 2609.29951 (abstract only) | full text not read |

---

<!-- FILE: 13_FINAL_VERDICT.md -->

# 13 — Final verdict

## **CONDITIONAL GO（候補 A のみ、弱い条件付き）— 実績 40 / 潜在 63 / 継続 48**
候補 C は本ラウンドでは形式化のみ（保留）。他は NO-GO（本ラウンドの旗艦として）。

### 採点（100 点：重要性25・新規予測25・数学25・先行研究差15・実験10）
| ID | 実績 | 潜在 | 継続 | M 段階 | 判定 | 主な理由 |
|---|---:|---:|---:|---|---|---|
| **A (06)** | **40** (14/8/7/5/6) | **63** | **48** | M2 達成、M3 部分（事前固定の識別予測あり、ただし distinctive な順序予測は bigram と共有）、M4 初期（2160 run, 5 seeds, toy） | **CONDITIONAL GO** | Thm A.1 と census で Chang との厳密な差を確定。POS 事前登録 H_A は支持。しかし順序操作の効果は global Transformer の組合せ部分で 0（探索的） |
| C (03) | 8 | 52 | 35 | M1 | 保留（次の候補） | Zhang & Li との対応は有望だが定理・実験なし |
| B (07) | 5 | 40 | 15 | M1 | NO-GO | 固定 operator 依存 |
| D (08) | 5 | 35 | 15 | M1 | NO-GO | 既知の分離への還元リスク |
| E (02) | 3 | 35 | 10 | M0–M1 | NO-GO | Yang と問いが競合しない |
| F (09) | 3 | 35 | 10 | M1 | NO-GO | protocol 未定義 |
| G (04), H (05) | 0 | 15 | 5 | M0 | 足切り | — |

潜在点の前提（A）：(i) Conjecture A.6 が証明され、(ii) FUNC-overlap at scale で Q の CI が 0.5 未満（laminar 支持）となり、(iii) それが 2 種以上の群・2 種以上のアーキテクチャで再現すること。どれかが外れれば潜在は 40 台に落ちる。

### なぜ GO ではないか
GO の必要条件のうち「既存 baseline より追加説明力」は事前登録検定では満たした（β_reach > 0、bigram 統制後）。しかし (1) 06 に固有の順序（crossing）予測は隣接対統計でも出る（Prop A.5）、(2) global Transformer の組合せ部分ではその順序効果が観測されない、(3) 正の効果は形の間の差で、未統制の高次 tuple 被覆が説明する可能性が残る、(4) 実験規模は 5 語の inductive-bias probe に限られる。

### なぜ NO-GO ではないか
未達の条件が二つに特定でき（Conj A.6 と FUNC-overlap at scale）、どちらも次の一手で成否が判定でき、コードと事前登録の雛形が既にある。今回の部分結果（Thm A.1、census の厳密比較、overlap-chain 証拠、bigram 反例）は確実。未実施の理由は CPU 制約（pilot は記憶領域）であって、仮説が閉じたためではない。

### TCS #1 との比較
現時点の成果は TCS #1 に**及ばない**。TCS #1 は一般クラスに対する完結した学習定理で、今回は (a) 一つの有限族上の閉包作用素の比較と (b) toy の実験。TCS #1 を超える道筋は一本だけ：「Transformer の組合せ汎化は Chang の path coverage ではなく laminar coverage に従う」という法則が規模を上げて成立し、その coverage を一般の課題で定義・証明できる場合。これが否定されれば A は凍結。

### 最後の問いへの回答（一段落）
06・07・03・08 の数学が Chang・Yang・Pruthi から得られないものとして今回**確立できた**のは、06 だけに関する次の点に限られる：同じ正例証拠から、Chang の coverage（任意の index set・任意の文脈・任意の順での代入の path 閉包）は rank-4 の全 2672 個の unimodular 最小標本で全組合せを被覆するが、06 の laminar 再構成は 576 個で失敗し、その失敗は index set の局所性ではなく「重なり合う代入の逐次連鎖」を要する項目にちょうど現れる（Thm A.1, Prop A.2–A.3、正例上の厳密な主張）。他方、06 の看板である「交差配置でだけ失敗する」という順序予測は、隣接対統計（bigram・Pruthi の D_pair 型）でも同じ D4 対称で出るため識別力がなく、事前登録した 5 語の正例 LM 実験では 06 到達性が bigram を超える説明力を示した一方、global-attention Transformer の組合せ部分では順序だけを変えた効果は観測されなかった。07・03・08 については、Yang（表現可能性）や Pruthi（module 列の統計）と競合する予測を今回は一つも確立していない（03 は Zhang & Li との対応の形式化のみ）。したがって答えは「Chang の coverage を laminar 側に精密化する数学的候補と、その toy での部分的な支持までは確立したが、それが Transformer の汎化を説明するかは規模を上げた FUNC 実験なしには判断できない」である。

---

<!-- FILE: 14_NEXT_PROMPT_OR_FREEZE.md -->

# 14 — Next round (conditional) and freeze conditions

## 条件付き次ラウンド（A：laminar coverage vs path coverage）
**前提資源**：GPU（単一で可）または長時間 CPU。外部 API・有料資源は不要。

1. **数学（先に）**：Conjecture A.6 を (a) 312 ケースで計算検証（laminar path 閉包を実装し `laminar_reach` と比較）、(b) 一般 k, r で証明。失敗したら最小反例を記録し、正しい laminar 閉包を定義し直す。
2. **FUNC-overlap（事前登録してから）**：`code/func_overlap_data.py` / `func_train.py` を用い、S4 と A5（＋可能なら PSL(2,7)）で、L/P/U の各クラスが十分な大きさを持ち、かつ L の正答率が chance を明確に超える訓練密度・学習長を pilot で決め（pilot は別ディレクトリ・開示）、その後に Q = (acc_P − acc_U)/(acc_L − acc_U) を 5 seeds × 2 アーキテクチャで測る。判定は 10_TRANSFER_AND_DESIGN の規則。統制：P と L の witness 数（k）と最短 path 長、出力分布。
3. **POS の残課題**：高次 tuple（triple）被覆の統制で pooled β_reach が残るか。

## 凍結条件（どれか一つで A を凍結）
- FUNC-overlap で Q の 95% CI が 0.5 を上回る（Chang の path coverage が P 項目の汎化を説明）。
- Conjecture A.6 が偽で、laminar 閉包を正しく定義し直しても Chang coverage との差が隣接対・tuple 被覆で説明される。
- triple 被覆の統制で POS の pooled β_reach が 0 を含む。

## 再開しないもの
B, D, E, F, G, H は本ラウンドの理由で凍結。C は「Zhang & Li の正規剰余類観察を、計算モデルを固定した定理として 03 の qcmp/cmp の差で説明できる」見込みが具体化した場合のみ（O5）。
