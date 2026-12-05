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
