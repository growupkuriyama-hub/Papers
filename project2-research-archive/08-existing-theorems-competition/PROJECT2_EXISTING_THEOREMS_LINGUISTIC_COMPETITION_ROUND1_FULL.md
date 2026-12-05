# PROJECT2 — Existing theorems → linguistic significance: competition Round 1 (FULL)

Branch: project2/existing-theorems-linguistic-competition-research · base origin/main 04b687c40cabd6afaed7520426af65a8aa0ff37d · 2026-12-05

**判定：NO-GO — 実績 40 / 潜在 52 / 継続 20（最良候補 A = 06 OFET + 07 の X_{k,r}）**


---

<!-- FILE: 00_PROGRESS.md -->

# 00_PROGRESS — Project #2 RESET: existing theorems → linguistic significance, Round 1

## 開始点
- 開始日時: 2026-12-05 17:35 JST
- Repository: `growupkuriyama-hub/Papers`（clone URL `https://github.com/growupkuriyama-hub/Papers.git`、読み取りは匿名 HTTPS で成功）
- 実測 origin/main SHA（`git ls-remote`, 2026-12-05 17:35 JST）: `04b687c40cabd6afaed7520426af65a8aa0ff37d`
  - 過去の記録値と一致したが、決め打ちではなく実測による。main の最新 commit: 2026-12-03 13:31 UTC "Refresh 09 (Frames versus Exemplars) PDFs ..."
- 作業 branch: `project2/existing-theorems-linguistic-competition-research`（remote に未存在だったので main から新規作成）
- 作業 directory: `research/project2-existing-theorems-linguistic-competition/round1/`

## 権限
- `add_repo`（push 権限での接続）は auto-mode 分類器により拒否された（[Unauthorized Access]）。迂回しない。
- したがって push は行わない／できない前提で local commit を続け、main を base とする incremental bundle を作成・検証する。

## 原稿 blob SHA（main @ 04b687c）
| 候補 | パス | blob SHA | 行数 | 参照値との一致 |
|---|---|---|---|---|
| A | 06_ofet/main.tex | eb738ac8cd3d8c2b3f06e76b631d9d006d56bb1e | 5802 | 一致 |
| B | 07_Minimal_Observation_Is_Not_Enough/main.tex | 5161d73c79ef2468fcead694f58216d2192ee4f3 | 1465 | 一致 |
| C | 02-v5-mcfg-regular-skeletons/main.tex | bfc41d8b2b5367a40ae9e8af52ac65eaa2b5f8d0 | 1390 | 一致 |
| D | 03_scl-compression/main.tex | 63bdd01571d24f18b9ece3f0a4756cd40660925e | 3696 | 一致 |
| E | 09_typed-fcp-fkp/main.tex | d48626fb007aa2698677abc0bc04aabf08d43f7d | 1609 | 一致 |
| 補 | 01_fixed-h-cfg/main.tex | 637ee59131f40db3f2ad0ed1bb151adaed0f26a3 | 2670 | — |
| 補 | 02-v3-cfg-typing-classification/main.tex | 3bcca8b6bd0779e1d87e7a4fcc080440d3b5ba1d | 2207 | — |
| 補 | 02-v4-fixed-s-mcfg/main.tex | 079d3cf6d30e74409992fd38ba69583361e59295 | 12626 | — |

`07_observation-is-not-enough/` は `.gitignore` のみの空ディレクトリ（実体なし）。07 は大文字版を使用。

## Checkpoints
| # | 内容 | local commit | push |
|---|---|---|---|
| 0 | 00_PROGRESS 作成 | 514a257b | 不可（`add_repo` push 権限は auto-mode 分類器で拒否、`git push` も同分類器で拒否。迂回しない） |
| 1 | 01_ASSET_AUDIT | afb7fde5 | 不可 |
| 2 | 02/03、第一次 dossier 04–08 Part I、09_PREREG（選抜＋上位2の仮説） | d7f267f3 | 不可 |
| 3 | A・C の集中探索（定理 A.1–A.4、反例 A.5、C.N、C.T、C.T′、C.S、census） | ae033c9c | 不可 |
| 4 | 10–15、code/README、全コード再実行、FULL、bundle | (final commit; SHA は最終報告) | 不可 |

## 判定
NO-GO — 実績 40 / 潜在 52 / 継続 20（最良候補 A）。14_FINAL_VERDICT 参照。

## 未完・未実施
- 人間データの取得と解析（公開の試行レベルデータが見つからない）
- B1–B5、D1–D5、E2–E5（第一次選抜で落選）
- 定理 A.3 の最小性の一般証明、深さ混合の交差言語の下界
- 文献の本文逐語精読（Bach 1986, Shieber 1985, Hyman 2006 は二次資料・抽象のみ）

## 次の単一タスク
- なし（凍結）。再開条件は 15_NEXT_PROMPT_OR_FREEZE.md

---

<!-- FILE: 01_ASSET_AUDIT.md -->

# 01 — Asset audit（5原稿の実物監査）

全て `origin/main` = `04b687c40cabd6afaed7520426af65a8aa0ff37d` の実ファイルから読んだ。blob SHA は 00_PROGRESS の表（依頼者の参照値と全て一致）。
ラベル：`[ASSET]` は既存原稿の主張（今回の証明ではない）。読んだ範囲を明記し、読んでいない箇所の主張は推定しない。

## 0. 読んだ範囲
| 候補 | ファイル | 読んだ行 | 読み方 |
|---|---|---|---|
| A | 06_ofet/main.tex | 58–470（序論・設定・R_{m,q} 冒頭）、1242–1440（X_{k,r}）、2388–2790（ordered scheduling）、2968–3101（hierarchy・Discussion）、定理一覧（grep で全 \begin{theorem} 等） | 逐語（指定範囲）。Appendix の証明本体（4109 以降）は定理文のみ |
| B | 07_Minimal_Observation_Is_Not_Enough/main.tex | 640–930（R_{m,q} の最適化分離・universal penalty）、1168–1380（architecture・Discussion）、定理一覧 | 逐語（指定範囲） |
| C | 02-v5-mcfg-regular-skeletons/main.tex | 108–256（序論・主定理 A, D）、300–330（クラス定義）、1050–1220（主定理・限界・rem:projections・op:fanout-two・結論） | 逐語（指定範囲）。Theorem L の証明本体は未精読 |
| D | 03_scl-compression/main.tex | 447–470（safety 定義）、1414–1442（可換崩壊）、2684–2780（構造二分法・三分法）、3377–3420（Discussion） | 逐語（指定範囲）。CR 飽和の証明（1862–2600）は定理文のみ |
| E | 09_typed-fcp-fkp/main.tex | 105–200（序論・主定理）、603–730（kernel 下界）、865–1165（上界・culminative・ideal・two-marks・mark-total） | 逐語（指定範囲） |
| 補 | 01, 02-v3, 02-v4 | 02-v5 の序論で引用される量化順序（LG 境界）のみ確認。本文未精読 | `[PARTIAL]` |

## 1. 候補 A — 06 OFET
**対象クラス**：(i) 有限 CFG 族 R_{m,q}（長さ3、|Σ| = q + m + qm）、(ii) 有限族 X_{k,r} = {a_{1,i1}…a_{r,ir} b_{1,i1}…b_{r,ir}}（スロットごとに**別の字母**、|X| = k^r）。学習器は**固定の** reconstruction operator（CFG: B_h, Rules R1–R5; MCFG: 06 §2 で独自に仕様化した occurrence learner M1–M3）。「characteristic」は当該 operator の locking sample の意味（06 l.214 で明言）。

| 主張 | 位置 | 量化・仮定 | 種別 |
|---|---|---|---|
| Learner monotonicity：h ⪯ g なら L(B_g(K)) ⊆ L(B_h(K))、cd_h ≤ cd_g | prop:learner-monotone, l.281 | 比較可能な observer のみ。真の tradeoff は incomparable observer に限る | `[ASSET]` 新規性は著者主張、内容は初等 |
| R_{m,q} の三資源 Pareto 前線、cmp = qm、矩形閉包と spanning tree | thm:cmp, thm:frontier, cor:tree-count | 固定 B_h、有限族、compulsory rigidity witnesses を固定 | `[ASSET]`（Riguet の difunctional、graphic matroid は既知と原稿自身が明記 l.142–145） |
| X_{k,r}: h_slot で 2r[1+r(k−1)] 以下、h_idx で 2rk^r ちょうど | prop:slot-upper, lem:index-rigidity | 06 の MCFG learner、符号長 ‖K‖_+ = Σ max(1,|w|)。07 は (2r+1) 規約で別 | `[ASSET]` |
| affine/lattice span 下界、unimodular でも rank 4 で不足 | thm:slot-affine-invariant, thm:slot-lattice-invariant, prop:unimodular-not-sufficient | 二値 index 族の最小基数 sample に限定 | `[ASSET]`（census による観察を含む） |
| **Alternation = 正確な fan-out 閾値** f_min(U,D) = alt(U,D) | thm:alternation-fanout-threshold, l.2510 | 骨格 A_1<…<A_r<B_1<…<B_r（**A 半分と B 半分が同順序** = 交差型）、必要な端子を区間の和で覆う純組合せ命題 | `[ASSET]`、証明は自己完結で初等（l.2540–2583 を確認、正しい） |
| **Multiway scheduling** f_min(B_1..B_t) = bc = max_j r_j(cc), d_j = 2r_j(c) − 1[c_1=c_m=j] | thm:multiway-support-scheduling, l.2679 | 同上。`doubled` = 骨格が A 半・B 半で同じスロット順を2回読むこと、`reduced` = 中立スロット消去後の色語 c、色 = 子ブロックのラベル | `[ASSET]` 証明確認済み |
| rank 4 mixed shapes の critical matching：crossing ⇔ 非 locking、非 locking 順序は D_4 | thm:critical-matching-package | 二つの mixed rank-four sample shape に限定 | `[ASSET]` 証明は sketch + 付録 |
| width–anchor Pareto {(2,1)}, {(2,2),(3,1)}, {(4,1)} | thm:hierarchy-package (iii) | **固定 critical-module library** に相対的。一般 MCFG の下界ではない | `[ASSET]` |

**読み取り上の注意（今回の監査で確定）**
- 06 l.93–95：「X_{k,r} は有限テスト族で、MCFG 言語クラスを分離する役割ではない」。
- doubled word cc は X_{k,r} の線形化（交差依存）から来る。入れ子線形化 A_1…A_r B_r…B_1 では色語は c·c^R になり、式 (†) は変わる（→ 04_A で今回証明）。原稿はこの依存性に触れていない（grep `nested` は critical matching の「nested order」＝子ブロック配置の意味でのみ使用。**依存の線形化**としての nested とは別概念）。この二つの「nested」を混同しない。

## 2. 候補 B — 07 Minimal Observation
| 主張 | 位置 | 量化・仮定 | 種別 |
|---|---|---|---|
| bounded-observer compilation（universal product） | thm:threshold, l.312 | 背景事実（原稿自身が "background" 節） | `[KNOWN]` 扱い |
| Reconstruction monotonicity、kernel invariance | thm:monotonicity, prop:kernel-invariance | 06 prop:learner-monotone と同内容 | `[ASSET]`（06 と重複、1回だけ数える） |
| 二つの incomparable maximally coarse safe observers H^−（像 qm）と H^+（像 q(m+1)） | prop:R-coarsest, l.654 | R_{m,q} に限定 | `[ASSET]` 証明確認 |
| 最小像の observer の最小 cd = 4(m²+2qm−m)、全体最小 = 4(m²+qm+q−1)、差 4(m−1)(q−1)、argmin が交わらない | thm:R-separation, l.802 | 固定 CFG constructor、‖K‖ = Σ(|w|+1) | `[ASSET]` |
| q = m² で像比 → 1、cd 比 → 2 | cor:R-asymptotic | 同上 | `[ASSET]` |
| universal observer は R_{m,q} で全目標を特徴標本にする | cor:universal-penalty | 固定 constructor。任意学習者の主張ではない（原稿 Discussion も同旨） | `[ASSET]` |
| X_{k,r} で trivial observer: MCFG constructor 1+r(k−1) 語、CFG constructor k^r 語（全目標） | thm:X-cost, thm:X-cfg-no-generalization, cor:X-architecture-gap | 符号長 (2r+1)。**CFG constructor の汎化不能の証明は Lemma interval dichotomy (ii) で「スロットごとに字母が disjoint」を使う**（l.1210） | `[ASSET]` 証明確認 |

**重複規則**：X_{k,r} に関する 06/07 の結果は同一族・同一現象。今回の採点では A 側で一度だけ数える（07 固有資産は R_{m,q} の observer 最適化分離と universal penalty）。

## 3. 候補 C — 02-v5 Regular Skeletons
| 主張 | 位置 | 量化順序 | 種別 |
|---|---|---|---|
| 主定理：S_R ∈ LECom、膜所属が (ρ_R(w), N_ℓ(w)) にのみ依存、s ⪯ (c_Σ, b_ℓ, ρ_R)、L ∈ C^{f}_{s}（(f,s)-tuple-substitutable f-MCFL）⇒ 任意の reduced good fan-out ≤ f, rank ≤ r 表示 G で τ(G,s) ≤ poly(v, θ_G)、次数は R, Σ, ℓ, f に依存 | thm:A / thm:main, l.154, l.1053 | ∀R∈LECom ∀ℓ,f,r ∀L（条件付き）∀G：多項式。**typing s は (c,b_ℓ,ρ_R) を細分**する必要 | `[ASSET]` |
| Locally counting targets（1状態の場合） | thm:L, cor:local | — | `[ASSET]` |
| 回復可能 ⇔ S_R ∈ SL*LG、SL*LG = LECom | thm:C, thm:SLLG-LECom | 装飾法の存在の特徴付け | `[ASSET]` |
| 限界：S_R ∉ LECom なら LG 装飾では R を決定できない | thm:limits, l.1124 | **方法の限界であって τ の下界ではない**（原稿 l.1180 Remark が明言） | `[ASSET]` |
| 最小例：(b) 散在パターン a⋯b に**中立文字 c** を加えると LECom 外（{a,b} だけなら locally testable） | ex:minimal (b), l.1160 | — | `[ASSET]`（今回 C 候補の急所に直結） |
| rem:projections：消去射影は Theorem B の外、結合した命題は open | l.1174 | — | open |
| op:fanout-two：f ≥ 2 で LG 外の各擬多様体が多項式特徴データを失う typing を含むか | l.1191 | 02-v5 は解かない | open |
| 骨格 R 単独・typing ρ_R では τ は定数 | l.1182 | → **計数条件がなければ主定理は自明** | `[ASSET]` |

02-v3（fan-out 1 の typing 側境界 LG、U1 の個別 typing 例）は 02-v5 序論の引用（l.130–136）でのみ確認。`[PARTIAL]`。
SL の二義：本報告では下正則の strictly local を **SL_k（strictly k-local）**、代数の semilattice を **Sl**（または J₁）と書き分ける。原稿の `\SL*\LG` は**半束**の意味。

## 4. 候補 D — 03 SCL Compression
| 主張 | 位置 | 量化 | 種別 |
|---|---|---|---|
| Safe_f(h;L) ⇔ (f,h)-tuple-substitutable（同じ述語の二つの名） | scl:def:safety, l.447 | — | 定義 |
| 可換構文モノイドなら cmp_1 = cmp_2 = … | group:thm:commutative-collapse | 個別言語 | `[ASSET]` 証明確認（初等） |
| 構造二分法：V_ab ⊄ V ⇒ V ⊆ Com または V ⊆ CR | global:thm:structural | 擬多様体 | `[ASSET]` |
| 三分法 ch(V) ∈ {1,2,∞}、ch = ∞ ⇔ M_ab = Synt({ab}) ∈ V | global:thm:trichotomy | **擬多様体全体の一様**高さ。個別言語の列は単調有界で必ず安定 | `[ASSET]` |
| cmp_1(L_G) = χ(G)、NP 完全 | graph 節 | 明示入力 | `[ASSET]`（彩色への還元自体は今回新規と数えない） |
| CR 内の高さ1境界（全群が可換な CR 擬多様体で ch = 1 か） | Discussion 1 | open | open |

## 5. 候補 E — 09 Typed FCP–FKP
| 主張 | 位置 | 量化 | 種別 |
|---|---|---|---|
| kernel capture 補題 | lem:capture | 任意言語（有限性不要） | `[ASSET]` |
| kernel 下界 ρ|N|max(κ,1) ≥ |R|、total length ≥ 2√|R| | thm:general-lower, cor:capture-total | **有限**言語、capture 条件 (eq:capture) | `[ASSET]` |
| L_n：根から葉への全経路がちょうど n 個の構成子を通る項（二項 ⟦xy⟧ と標識付き単項 ⟬x⟭）。M_n = 少なくとも一つの標識 | 序論 l.160– | 有限族、固定字母 | 定義 |
| M_n の kernel 下界 3·2^n − n − 5、文脈側は product size O(n²)（文脈長 ≤ 2n） | thm:deletion, prop:untyped-frames | — | `[ASSET]` |
| **culminative（Remark、命題ではない）**：L^1_n（ちょうど一つの標識）は全語が長さ ≥ 3·2^{n−1}。kernel κ ≥ 3·2^{n−1}、untyped context も ρ+ℓ ≥ 3·2^{n−1}。J_n が両側を同程度で与える ⇒ untyped gap が**消える（両側とも長い）** | prop:culminative（実体は `\begin{remark}`）, l.1019 | — | `[ASSET]`。**ラベルは prop: だが環境は remark**（訂正表に記録） |
| at least two marks：kernel 下界持続、t-typed context は total O(n²) | prop:two-marks, l.1106 | n ≥ 3、observer t = min(#⟬,2) | `[ASSET]`（n ≤ 5 は計算機確認と原稿注記） |
| Hyman (2006) への言及 | l.1015 | 原稿自身が「analogue」と書く | 類推 |

**監査で確定した事実（E1 に直結）**：L^1_n で gap が消える理由は原稿の証明文そのものが「各語が長さ ≥ 3·2^{n−1}」であること（l.1022–1024）。つまり exactly-one 制限は**最小語長を指数にする**ことで両側を長くしている。標識の個数制約そのものの効果とは原稿の範囲では分離されていない。

## 6. 過去の凍結から引き継ぐ教訓（実際に取得した箇所）
- RS 言語学的意義 Round 1 要約（Project doc を全文取得）：(a) 自然言語由来の障害は非構成素因子から生じた（Theorem C-sep）、(b) Prop. N：一回転の可視入れ子 {u φ(u)^R} は 4 型で RS、Prop. M：標識付き鏡像は CE 代入可能、**標識付きコピーは RS 外**、(c) 06 の R1：忠実な語彙化で RS と μ は不変、情報を失う POS 化は分類を変える。→ A 候補で「入れ子 vs 交差」を扱う際、**共有字母のコピーは CFG 側で既に障害がある**ことを前提にする（今回これを新発見と数えない）。
- 意味の合成性 Round 1（FULL の 05/11 節を検索で取得）：B.4 長方形基準（四項類推の健全性）、3×4 反例は「未確認の新規性」を前提にしない。06 の二部グラフ露出と B.4 の観測グラフは形式的に類似（被覆されたセルの連結成分による補完）だが、操作と観測が同じことは証明されていないので一つの理論とみなさない。
- 共通の失敗型（依頼書 §2.2）：oracle 先与え、仮定した線形化から境界を導く、既知定理の直接帰結、局所性と情報量の混同、観測表現への普遍性の埋め込み、非構成素全因子代入の失敗を構成素学習と同一視。

## 7. 誤り・訂正表（原稿は変更しない）
| # | 原稿 | 内容 | 影響 |
|---|---|---|---|
| E-1 | 09 l.1019 | ラベル `prop:culminative` だが環境は `remark`（依頼書は prop と記載）。主張の内容自体は正しい | 引用時は Remark と呼ぶ |
| E-2 | 06 全体 | "nested" が子ブロック配置（critical matching の型）を指す。依存の線形化（入れ子型 vs 交差型）とは別概念 | A の言語学的読み替えで混同の危険。04_A で用語を分離 |
| E-3 | 07 l.1210 | CFG constructor の汎化不能は「スロット間で字母が disjoint」を本質的に使う | 共有字母（実言語の NP/V）への移送は自明でない。04_A で検査 |
| — | 証明の誤りは今回読んだ範囲では見つからなかった | — | — |

---

<!-- FILE: 02_LINGUISTIC_LITERATURE.md -->

# 02 — Linguistic literature, phenomena, closest prior theories, data status

取得状況ラベル：`[FULL TEXT]` 本文を読んだ／`[PARTIAL]` 一部／`[AUTO EXTRACTION]` 取得ツールの抽出（小モデル経由の要約。逐語精読ではない）／`[ABSTRACT ONLY]`／`[SECONDARY]` 二次資料経由／`[UNAVAILABLE]`。
今回 WebFetch で読んだものは全て `[AUTO EXTRACTION]` であり、逐語精読とは呼ばない。

## A. 交差依存・入れ子依存（候補 A, B, C に共通）
| # | 文献 | 状況 | 本研究に使う内容 | 本研究との差 |
|---|---|---|---|---|
| A-1 | Shieber, S. M. (1985). Evidence against the context-freeness of natural language. *Linguistics and Philosophy* 8(3):333–343. doi:10.1007/BF00630917 | `[SECONDARY]`（講義資料 Kallmeyer、linglib による再述）＋冒頭頁 `[PARTIAL]` | スイスドイツ語の与格/対格名詞句と格を選ぶ動詞の交差配列。準同型 f と正則言語 w a* b* x c* d* y の交わりが {w a^m b^n x c^m d^n y}（文献により a/b の割当てが異なる）。 | 弱生成力の主張。学習の主張なし。**計数像は証明技法の産物**で、元の現象は格の列の一致（コピー型）である |
| A-2 | Bach, E., Brown, C., Marslen-Wilson, W. (1986). Crossed and nested dependencies in German and Dutch: A psycholinguistic study. *Language and Cognitive Processes* 1(4):249–262 | `[SECONDARY]`（複数の後続論文の要約が一致） | 依存2個では差なし、3–4個で交差（オランダ語）が入れ子（ドイツ語）より理解しやすい | 処理（理解・容認性）の研究。学習ではない |
| A-3 | Yadav et al. (2025). Revisiting Bach et al. (1986). *Glossa Psycholinguistics*（web 実験の追試） | `[ABSTRACT ONLY]`（検索断片） | 追試で交差の容易さを再現、依存の局所性（dependency locality）で解釈 | 処理。最強の競合理論の一つ（DLT/局所性） |
| A-4 | de Vries, M. H., Petersson, K. M., Geukes, S., Zwitserlood, P., Christiansen, M. H. (2012). Processing multiple non-adjacent dependencies: evidence from sequence learning. *Phil. Trans. R. Soc. B* 367:2065–2076 | `[AUTO EXTRACTION]`（PMC3367682） | 4組の音節対（各音節は A にも B にもなる＝**共有字母**）、訓練 48 文字列、違反検出。依存3個では入れ子の中間位置が難しい、2個では差なし。ドイツ語/オランダ語母語話者で大差なし | 系列処理課題。新しい組合せへの汎化は直接は測っていない |
| A-5 | Öttl, B., Jäger, G., Kaup, B. (2015). Does formal complexity reflect cognitive complexity? *PLoS ONE* 10(4):e0123059. doi:10.1371/journal.pone.0123059（CC-BY） | `[AUTO EXTRACTION]`（PMC4401728） | 20 の A–B 音節対（A は e/i、B は o/u を含む、対は頭子音で対応）、依存 2–4、訓練 240 文字列を各1回、文法性判断。両条件とも学習、入れ子と交差に**差なし**（Exp1 t(28)=0.08, Exp2 t(38)=−0.56）。生データの公開は本文抽出からは確認できず | **共有字母**（A 音節はどのスロットにも出る）。テスト文字列が訓練にない新規組合せかは明記なし（抽出の範囲） |
| A-6 | Uddén, Ingvar, Hagoort, Petersson (2012). Implicit acquisition of grammars with crossed and nested non-adjacent dependencies: investigating the push-down stack model. *Cognitive Science* 36 | `[ABSTRACT ONLY]` | 交差と入れ子の獲得に質的差なし。push-down stack モデルへの反論 | 同上 |
| A-7 | Kuhlmann, M., Nivre, J. (2006). Mildly non-projective dependency structures. COLING/ACL；Kuhlmann, M. (2013). Mildly non-projective dependency grammar. *Computational Linguistics* 39(2) | `[ABSTRACT ONLY]` | block-degree（= gap degree+1）、well-nestedness、treebank での被覆 | 構造の幾何の尺度（fan-out に対応）。**06 の run count と同種の量**なので A5 の還元候補 |
| A-8 | Gómez-Rodríguez, Weir, Carroll (2009). Parsing mildly non-projective dependency structures. EACL | `[ABSTRACT ONLY]` | gap degree k、well-nested の構文解析 | 処理複雑性 |
| A-9 | Gibson (1998/2000) DLT；dependency length minimization（Futrell et al. 2015 等） | `[UNVERIFIED]`（今回本文未取得） | 依存長の総和。交差と入れ子で総依存長が等しい（n²）ことは linglib の再述にあり | 数式の確認は未実施。**Bach の結果は依存長だけでは説明できない**との再述は二次資料 |

## B. 下正則音韻論（候補 C, D）
| # | 文献 | 状況 | 内容 | 差 |
|---|---|---|---|---|
| C-1 | Heinz, J., Rawal, C., Tanner, H. G. (2011). Tier-based strictly local constraints for phonology. ACL-HLT short, pp. 58–64. https://aclanthology.org/P11-2011 | `[AUTO EXTRACTION]` | TSL の定義（消去射影 E_T、tier 上の k-factor）。例：長距離異化（tier {l,r}、禁止 ll, rr）、長距離同化（禁止 lr, rl）、母音調和（透明母音・不透明母音の扱い）。固定 T, k で string extension class、正例から同定可能 | 言語集合の定理。学習は tier 既知の場合 |
| C-2 | Lambert, D., Rogers, J. (2020). Tier-based strictly local stringsets: perspectives from model and automata theory. SCiL | `[ABSTRACT ONLY]` | TSL の抽象的特徴付け、ラテン語の流音異化、ウイグル語の後舌調和を例示 | **TSL と LECom の関係は扱っていない（abstract の範囲）**。新規性は `[UNVERIFIED NOVELTY]` |
| C-3 | Hansson, G. Ó. (2001/2010) consonant harmony；Rose & Walker (2004) | `[SECONDARY]`（C-1 経由） | 子音調和の類型 | — |
| C-4 | Barrington, Immerman, Lautemann, Schweikardt, Thérien (2005). First-order expressibility of languages with neutral letters. *JCSS* 70 | `[UNVERIFIED]`（記憶。今回未取得） | 中立文字を持つ言語の代数 | **中立文字 ⇒ 構文半群が単位元を含む**は代数的には古典的事実。今回の補題 C.N はその初等的帰結として扱う |
| C-5 | McNaughton–Papert (1971)；Brzozowski–Simon (1973)、McNaughton (1974)：locally testable ⇔ 構文半群が LJ₁（= LSl） | `[KNOWN]`（教科書事実） | LT ⊆ LSl ⊆ LECom | C1 の基礎 |
| C-6 | Kaplan & Kay (1994)、Koskenniemi (1983) | `[KNOWN]` | 音韻規則系は正則（有限状態変換） | 02-v5 の結論が正則制約単独では自明になることの背景 |

## C. 語韻律（候補 E）
| # | 文献 | 状況 | 内容 | 差 |
|---|---|---|---|---|
| E-1 | Hyman, L. M. (2006). Word-prosodic typology. *Phonology* 23(2):225–257. doi:10.1017/S0952675706000893 | `[ABSTRACT ONLY]`＋`[SECONDARY]` | stress accent の定義的性質は obligatoriness（少なくとも一つの主強勢）。culminativity（高々一つ）は定義的でない（tone/accent 系や非韻律素性にも現れる）。制限 H 声調系で両性質の4組合せが全て見られる（二次資料） | 単位は**語の中の音節列**。09 の L_n（二分木項の単項標識）とは対象が違う |
| E-2 | van der Hulst, H. Word stress（Companion 章, 2018/2021 草稿） | `[AUTO EXTRACTION]`（検索断片） | 義務性は音韻語に成り立つ。頂点性は殆どの強勢系で成り立つが定義的でない（日本語の例） | — |

## D. 形態・カテゴリー（候補 B, D）
| # | 文献 | 状況 | 内容 |
|---|---|---|---|
| B-1 | Ackerman, F., Malouf, R. (2013). Morphological organization: the low conditional entropy conjecture. *Language* 89(3) | `[UNVERIFIED]`（今回未取得） | パラダイム・セル間の低条件付きエントロピー |
| B-2 | Clark, A., Eyraud, R. (2007) JMLR；Yoshinaka (2011) TCS；Clark (2010/2013) SCL | `[KNOWN]`（原稿の参考文献と同一） | 分布学習の基礎 |
| D-1 | Clark (2013) syntactic concept lattice；Wurm (tuple SCL) | `[SECONDARY]`（03 原稿の引用） | — |

## 取得できなかったもの・やらなかったこと
- Bach et al. (1986)、Shieber (1985)、Hyman (2006) の本文逐語精読はしていない（二次資料・抽象のみ）。
- 公開の人間学習データ（AGL の試行レベルの生データ）は見つけていない。Öttl et al. の生データの所在は未確認。
- StressTyp2、UniMorph、UD は今回取得していない（使う予定の検定が第一次選抜で落ちたため。04–08 参照）。
- 現在の年までの先行研究の網羅検索はしていない。下記の新規性は全て `[UNVERIFIED NOVELTY]`。

---

<!-- FILE: 03_FORMAL_SCOPE_AND_BRIDGES.md -->

# 03 — Formal scope, observation levels, resources, bridge ladder

## 1. 入力モデル（混同しない）
| 記号 | 入力モデル | 本ラウンドで使う箇所 |
|---|---|---|
| I-str | 表層の語列（文字＝語/音節/分節音） | A（AGL 言語、交差/入れ子断片）、C（音素列）、E（音節列） |
| I-cls | 語彙クラスへの投影（品詞・格クラス） | Shieber の準同型像（C3）、06/07 の slot observer |
| I-con | 構成素付き文字列 | 使わない |
| I-tree | 木（項） | 09 の L_n は二分木の**項の線形表記**（括弧記号を含む）であって語列ではない |
| I-dep | 依存グラフ | A1 の写像の始域 |
| I-morph | 形態素列 | 使わない |

## 2. 観測レベル O0–O5（依頼書の定義）と各候補
| 候補 | 原稿の学習モデル | O レベル | 注意 |
|---|---|---|---|
| A（06） | 固定 observer h の occurrence learner（MCFG, fan-out 2）、固定 B_h（CFG） | O0 + 固定 typing h（h_slot はスロット位置＝**位置クラスの oracle**、h_idx は語彙同一） | h_slot は「どのスロットか」を知る。これを語彙の位置クラス（O1 型付け）として正当化できるかが A1 の争点 |
| B（07） | 同上 | 同上 | universal observer の結果は固定 constructor について |
| C（02-v5） | 特徴データの存在（τ の多項式性）、typing s ⪯ (c_Σ,b_ℓ,ρ_R) | O0 + typing（骨格の構文射 ρ_R を見る：**制約そのものを知る oracle に近い**） | 典型的には s が ρ_R を細分する必要。O5 に近い |
| D（03） | cmp_f（最小 observer 像サイズ） | 学習モデルではない（記述量） | 認知コストと同一視しない |
| E（09） | 提示サイズ（文脈 vs 核） | 学習モデルではない（MQ 学習器の資源と対応） | 正例学習の資源とは別（09 §applications の転送のみ） |

## 3. 資源（同一視しない）
特徴標本（特定の operator の locking sample）／teaching dimension／Gold 同定／PAC／処理時間／受容性／頻度／生得知識。06/07 の全ての数値は**固定 operator の locking sample**であり、任意学習者の下界ではない（06 l.214、07 Discussion）。

## 4. 橋渡しの段階 L0–L5（各結果に付す）
L0 人工族の定理／L1 既知問題との形式的類似／L2 一次資料から独立に固定した断片で全仮定の成立を証明／L3 既存説明にない予測／L4 独立データで検証／L5 一般原理。

## 5. 各候補の到達目標（第一次選抜前に固定）
| 候補 | L2 の対象（一次資料で独立に固定） | L3 の候補 |
|---|---|---|
| A | (a) Öttl et al. (2015) の AGL 言語（共有字母の交差/入れ子）、(b) 位置クラス付き交差断片（Shieber 型の格対応、X_{k,r}） | 同じ訓練数・語彙被覆で、線形化（交差/入れ子）や訓練集合の順序構造が汎化を変える／変えない |
| B | 実在のパラダイム（格・性・数の syncretism）が R_{m,q} の衝突構造を持つこと | 細かいカテゴリーが汎化を損なう条件 |
| C | 一次文献の音韻制約の構文半群が LECom に入るか | 透明要素・順序感応性と特徴データの関係 |
| D | 実在の一致制約の cmp_f | arity を上げると必要資源が増えるか |
| E | 語韻律（音節列上の強勢）で obligatory/culminative を区別した場合の FCP/FKP | 標識数と提示サイズの関係 |

---

<!-- FILE: 04_A_OFET.md -->

# 04 — Candidate A (06 OFET): dependency geometry and positive-data learning

## Part I — First-round dossier（第一次選抜、集中探索の前に固定）

**(1) 一次文献の問題。** 交差依存（オランダ語・スイスドイツ語の動詞群）と入れ子依存（ドイツ語）は依存の数・距離（総依存長は同じ）・語彙が同じで線形順序だけが違う（A-2, A-9 二次資料）。処理では交差が易しい（Bach et al. 1986, Yadav et al. 2025）。**学習**では AGL で差がない（Öttl et al. 2015）か、交差の方がやや良い（de Vries et al. 2012）。形式言語理論は交差を「より複雑」（MCSL）とするので、「形式的複雑性は認知的複雑性を反映するか」は Öttl らの明示的な問い。

**(2) 実例。** 肯定例：Öttl et al. の交差言語 A1A2A3B1B2B3 と入れ子言語 A1A2A3B3B2B1（一次資料が定義、20 の A–B 対）。対照：同じ語彙・同じ長さの入れ子言語。スイスドイツ語の格選択（Shieber 1985、二次資料経由）。自作例は使わない。

**(3) 既存定理の仮定と結論。** 06/07 の X_{k,r} = {a_{1,i1}⋯a_{r,ir} b_{1,i1}⋯b_{r,ir}} は**位置ごとに別の字母**を持つ有限の交差断片。07 thm:X-cfg-no-generalization：CFG constructor は任意の observer で L(B(K)) = K（汎化なし）、06/07：fan-out 2 learner は 1+r(k−1) 語で locking。06 thm:multiway：子ブロックを同時に置く最小 fan-out は二重色語 cc の最大 run 数。**未確認の仮定**：(i) 位置ごとに別字母（実在の AGL や自然言語では同じ語彙が全位置に出る）、(ii) 交差線形化（入れ子では二重語が c·c^R になるはず）、(iii) 学習器が固定 operator であること。

**(4) 最も強い既存理論。** (a) 処理：依存の局所性／DLT／memory-based（Yadav et al. 2025、Bach et al. 1986）。(b) 学習：系列学習の一般機構（de Vries/Christiansen、Uddén et al.：push-down stack モデルへの反論）。(c) 構造の尺度：block-degree/gap degree/well-nestedness（Kuhlmann 2013）。

**(5) 数学的橋渡し。** 依存構造 D（A_j と B_j の対）→ 骨格の線形化（交差 cc、入れ子 c c^R）→ 06 の色語 → bc。CFG constructor 側は 07 の区間二分法を入れ子線形化で再証明する必要。

**(6) 検証可能な差。** 「CFG 型の分布学習器は交差を汎化できず入れ子は汎化できる、fan-out 2 学習器は両方を線形データで汎化」→ 人間で入れ子優位が出ないこと（Öttl: 差なし）は CFG-only 学習器を棄却し fan-out 2 学習器と整合。主要な交絡：処理負荷、共有字母、テスト項目が新規組合せか不明、生データなし。反証規則：人間が交差を汎化できない（新規組合せで chance）なら fan-out 2 learner モデルは棄却。

**(7) 急所（新しい数学）。** A-T1：入れ子線形化での run 数公式と、交差/入れ子の bc の比較（任意 r）。A-T2：07 の CFG 汎化不能定理が**入れ子では成り立たない**こと（線形サンプルの構成）。A-T3：共有字母（実際の AGL）への移送：交差の汎化不能が残るか、壊れるか。

**(8) 最強の反例・失敗条件。** (i) 共有字母では語彙の同一性が位置を跨ぐので 07 の区間二分法 (ii) が壊れ、CFG constructor も一部汎化するかもしれない。(ii) 固定 operator の性質であって任意学習者の性質ではない（スロット対応を prior とする構造化学習器は CFG でも汎化する）。(iii) 06 の run 数は block-degree の言い換えに過ぎないかもしれない（A5）。

**第一次評価（集中探索前）**：L1（X_{k,r} は交差断片の有限化として形式的に類似）。L2 の対象は一次資料で固定可能（Öttl の言語）。潜在 60、実績 0（未実施）、継続 —。

## Part II — Focused exploration (after prereg commit d7f267f3)

### 日本語要約
1. **A1（橋渡し）**：06 の X_{k,r} は「位置ごとに別の語彙を持つ、深さ r の交差依存断片」に正確に一致する（スイスドイツ語型の NP_j–V_j 対を位置クラスで型付けしたもの）。依存 D から 06 の色語への写像は「子ブロック = スロット集合、色語 = 線形化で読んだ必要端子の色列」で、**交差なら c·c、入れ子（ドイツ語型）なら c·c^R**。
2. **定理 A.1 [PROVED IN THIS RUN]**：入れ子線形化での最小 fan-out は d_j = 2r_j(c) − [c_m = j]。交差との差は 0 か −1 で、共通 fan-out の差も高々 1。06 の三つのマッチング（separated/nested/crossing）の閾値 2/3/4 は**入れ子線形化でも全く同じ**。r ≤ 7, t ≤ 4 の全 88,968 例で網羅探索と一致。
3. **命題 A.4（A5 の還元）[PROVED IN THIS RUN; KNOWN in substance]**：06 の d_j は、色 j の必要端子の集合が（他色の必要端子で区切られる）何個の極大区間に分かれるか、すなわち Kuhlmann の block-degree そのもの。**ordered scheduling 層は block-degree（gap degree+1）の言い換え**であり、言語学的応用としての新規性はない。
4. **定理 A.2 [PROVED IN THIS RUN]**：07 の「CFG constructor は交差断片で一切汎化しない」は、**AGL 実験と同じ共有字母**（A 音節がどのスロットにも出る、A と B の字母は互いに素）でもそのまま成り立つ。全部分集合での網羅確認（k=2,r=3; k=3,r=2; k=2,r=4 の |K|≤6）。
5. **定理 A.3 [PROVED IN THIS RUN]**：入れ子の位置付き断片 N_{k,r} では、同じ CFG constructor が 1+r(k−1) 語の星型標本で locking する（交差の k^r と対照的）。最小値が 1+r(k−1) であることは (k,r) ∈ {(2,2),(2,3),(3,2),(2,4)} で網羅確認、一般の下界は未証明。共有字母の入れ子でも同じ数値を計算で確認（証明はしていない）。
6. **反例 A.5 [COUNTEREXAMPLE]**：Öttl et al. の実際の設計のように**複数の深さを一つの言語に混ぜる**と、自明 observer では交差も入れ子も代入可能性を失い constructor は過剰汎化する。a/b の側パターンを見る有限 observer を入れると入れ子は回復（深さ{2,3}, k=2 で 5 語）、交差は回復しない（全12語でも過剰汎化）。
7. **言語学的帰結**：「連続部分列の代入だけで汎化する分布学習器（Clark–Eyraud 型、07 の CFG constructor）は、ドイツ語型の入れ子動詞群を線形データで学べるが、オランダ語・スイスドイツ語型の交差断片では、深さを固定しても、語彙を共有しても、**見た組合せ以外に全く汎化しない**」。人間の AGL では入れ子優位は見られない（Öttl et al. 2015：差なし）。テスト項目が新規組合せなら、人間はこの型の学習器ではない、という結論になる。ただし (a) この比較は計算前から既知だったので検証ではない、(b) 処理・系列学習の理論も入れ子優位を予測しない、(c) テスト項目の新規性が原典の抽出からは確認できない、(d) 実際の設計（深さ混合）では反例 A.5 によりモデル化自体が変わる。→ **L2（独立に固定された AGL 言語で仮定を検証）＋ L3 は自作の学習器モデル間の識別のみ、L4 未達**。

### A.1 Nested linearization of the scheduling theorem
**Setting.** Slots 1,…,r. A *crossed* skeleton is A_1<⋯<A_r<B_1<⋯<B_r; a *nested* (mirror) skeleton is A_1<⋯<A_r<B_r<⋯<B_1. For pairwise disjoint nonempty slot sets B_1,…,B_t, let c ∈ [t]^m be the reduced colour word (06 l.2652–2662) and let w be the word of required colours read along the skeleton: w = c·c (crossed) or w = c·c^R (nested). Let d_j := r_j(w), the number of maximal j-runs of w.

**Theorem A.1.** For the nested skeleton, disjoint supports S_j ⊇ \hat B_j with at most f_j interval components exist iff d_j ≤ f_j for all j, and
  d_j^{nest} = 2 r_j(c) − 1[c_m = j].
Consequently d_j^{nest} − d_j^{cross} = 1[c_1 = c_m = j] − 1[c_m = j] ∈ {−1, 0}, with −1 exactly when c_m = j ≠ c_1, and bc^{nest} ∈ {bc^{cross} − 1, bc^{cross}}.

*Proof.* The proof of 06 thm:multiway-support-scheduling (l.2705–2724) uses only (a) that a component of S_j cannot contain two required positions of colour j separated by a required position of another colour ℓ (which lies in S_ℓ), and (b) that the run intervals of distinct runs are disjoint. Neither uses the specific order of the B-half, so d_j = r_j(w) is the exact minimum for any linear order of required positions. For w = c·c^R, the runs of c and of c^R are each r_j(c) in number, and the last run of c merges with the first run of c^R exactly when they have the same colour, namely c_m; this happens for colour j iff c_m = j. ∎

*Check.* `code/a_scheduling.py` compares the formula with an exhaustive search over all labelings of neutral positions, for all colourings with r ≤ 7, t ≤ 4 (88,968 cases): no mismatch.

**Corollary A.1′.** For the three rank-four matchings, crossed vectors are (2,2), (3,2), (4,4) and nested vectors are (2,1), (3,2), (4,3): the common thresholds 2, 3, 4 are identical. Hence the 06 ordered-scheduling hierarchy does **not** distinguish cross-serial from nested linearization; it is driven by the alternation of child blocks in the slot order.

### A.4 Reduction of the scheduling invariant to block-degree
**Proposition A.4.** For any linear arrangement of required positions, d_j is the number of maximal blocks of the set P_j of colour-j positions inside the order restricted to P_1 ∪ ⋯ ∪ P_t. This is the block-degree of P_j in the sense of Kuhlmann (2013) (a block = a maximal segment of positions belonging to the set), computed after deleting neutral positions.
*Proof.* Immediate from the definition of runs. ∎
So the statement "least common fan-out = max block-degree of the children" is the familiar LCFRS fact that a rule's children of block-degree d need fan-out ≥ d, plus the observation that run intervals realize it. `[KNOWN in substance]`. The 06 theorem is a correct and clean formulation, but its use as a linguistic invariant reduces to the well-studied gap-degree/block-degree measures of dependency treebanks.

### A.2 Shared alphabet: no generalization on crossed fragments
**Definitions.** Let A = {a_1,…,a_k} and B = {b_1,…,b_k} be disjoint alphabets, φ(a_i) = b_i, r ≥ 1, and U ⊆ [k]^r nonempty. Put
  C_U := { a_{u_1}⋯a_{u_r} b_{u_1}⋯b_{u_r} : u ∈ U }   (crossed, shared alphabet).
Positions are 1,…,2r; slot j occupies j and r+j. An occurrence [x:u,v] (uxv ∈ C_U) occupies I = [|u|+1, |u|+|x|]; I *contains slot j* if j, r+j ∈ I.

**Lemma A.2.1.** (i) If I contains no complete slot, the context (u,v) determines at most one filling of I that yields a word of C_U. (ii) If x contains an A-letter and a B-letter, then every occurrence of x in a word of C_U occupies the same interval (its last A-letter is at position r); if moreover that interval contains a complete slot, x occurs in at most one word of C_U. If x contains letters of only one side, no occurrence of x contains a complete slot. (iii) If I is split into two adjacent nonempty intervals, at least one contains no complete slot.
*Proof.* (i) For each slot j at least one of j, r+j lies outside I and its letter (a_{u_j} or b_{u_j}) is in the context, so u_j is determined for every slot meeting I; the filling is then determined. (ii) Every word of C_U is (A-letters)^r(B-letters)^r, so an A-letter immediately followed by a B-letter must sit at positions r, r+1; this fixes the offset. If the interval contains slot j, it contains every position from j to r+j, so for t ≥ j it contains position t and for t ≤ j it contains r+t; thus every u_t is read from x, which fixes the word. A one-sided factor lies in one half and cannot contain both j and r+j. (iii) Any interval containing a complete slot contains r and r+1; two disjoint intervals cannot both. ∎

**Theorem A.2.** For every finite observer h and every finite K ⊆ C_U, L(B_h(K)) = K.
*Proof.* Exactly the induction of 07 thm:X-cfg-no-generalization with Lemma A.2.1 in place of 07's interval dichotomy. Claim: if [x:u,v] ⇒* y then uyv ∈ K. (R4) trivial. (R3) same context; IH. (R2) [x:u,v] → [x:u',v']: if x has an occurrence containing a complete slot, then by (ii) x is two-sided, both occurrences occupy the same interval, and x fixes the word, so (u,v) = (u',v'). Otherwise neither occurrence contains a complete slot (a two-sided x has one interval; a one-sided x never does); the IH gives u'yv' ∈ K, and (i) applied at the occurrence (u',v') gives y = x, so uyv = uxv ∈ K. (R1) [x_1x_2:u,v] → [x_1:u,x_2v][x_2:ux_1,v]: by (iii) one child, say x_1, has no complete slot; the IH gives uy_1x_2v ∈ K and (i) in the common context (u, x_2v) gives y_1 = x_1; the IH for x_2 gives ux_1y_2v ∈ K, which is the parent yield. Symmetric case alike. (R5) roots are [w:ε,ε], w ∈ K. Hence L(B_triv(K)) ⊆ K; by 07 thm:monotonicity the same holds for every h; sample consistency gives equality. ∎
*Scope.* Requires A ∩ B = ∅ (Öttl et al. 2015 satisfy this: A syllables have e/i, B syllables o/u). It does **not** cover designs where one syllable can be an A or a B element (de Vries et al. 2012), nor languages mixing depths (A.5).
*Check.* `code/a_exhaustive_crossed.py`: all subsets for (k,r) = (2,3), (3,2), distinct-letter (3,2), and all subsets of size ≤ 6 for (2,4): L(B(K)) = K in every case.

### A.3 Nested positional fragments: linear data suffice
**Definitions.** N_{k,r} := { a_{1,i_1}⋯a_{r,i_r} b_{r,i_r}⋯b_{1,i_1} : i ∈ [k]^r } with pairwise distinct letters a_{j,i}, b_{j,i}. Base word w_0 (all indices 1); w_{j,i}: w_0 with slot j's index changed to i. C := {w_0} ∪ {w_{j,i} : 1 ≤ j ≤ r, 2 ≤ i ≤ k}, |C| = 1 + r(k−1).

**Lemma A.3.1.** N_{k,r} is substitutable (trivial observer).
*Proof.* Letters are position-specific, so every occurrence of a factor x occupies a fixed interval I. If x, y share a context then they occupy the same I. A context (u,v) accepts x iff the indices it shows for the slots that have exactly one position in I agree with the indices x shows for those slots, and the context is consistent on slots entirely outside I; slots entirely inside I are consistent inside x (x is a factor of a word). If x and y share one context, they show the same indices on the partially covered slots; hence every context accepting x accepts y and conversely. ∎

**Theorem A.3.** C is characteristic for B_triv on N_{k,r}; hence the minimum characteristic cardinality is ≤ 1 + r(k−1) (versus k^r for X_{k,r} by 07).
*Proof.* Soundness: B_h is sound on h-substitutable targets (KuriyamaCFG, recalled in 06 §2; we use it as `[ASSET]`), and Lemma A.3.1. Completeness: let c_j := (a_{1,1}⋯a_{j−1,1}, b_{j−1,1}⋯b_{1,1}) and z_j(i_j,…,i_r) := a_{j,i_j}⋯a_{r,i_r} b_{r,i_r}⋯b_{j,i_j}. Let Q_j be the unary component of the state [z_j(1,…,1) : c_j] (observed in w_0). We show by downward induction on j that Q_j derives z_j(i) for all i ∈ [k]^{r−j+1}. For i_j = 1 split by (R1) a_{j,1} | z_{j+1}(1..)b_{j,1}, then z_{j+1}(1..) | b_{j,1}; the middle state is [z_{j+1}(1..): c_{j+1}], i.e. Q_{j+1}. For i_j = i ≥ 2: the state [z_j(i,1,…,1) : c_j] is observed in w_{j,i} with the same context c_j, so (R3, trivial observer) joins it to Q_j; splitting it gives the state [z_{j+1}(1,…,1) : (c_j-left·a_{j,i}, b_{j,i}·c_j-right)], which has the same factor as the Q_{j+1} state, so (R2) joins it to Q_{j+1}. With (R4) for a_{j,i}, b_{j,i}, Q_j derives a_{j,i} z_{j+1}(i') b_{j,i} for every i'. The case j = r uses z_{r+1} := ε (split a_{r,i} | b_{r,i}). At j = 1, c_1 = (ε,ε) and (R5) gives all of N_{k,r}. ∎
*Check and minimality.* `code/a_run_cfg.py`: the star sample is characteristic for (k,r) ∈ {(2,2),(2,3),(3,2),(2,4),(3,3)}; exhaustive search gives minimum exactly 1+r(k−1) for (2,2),(2,3),(3,2),(2,4). The trivial lower bound is k. General minimality: `[CONJECTURE]`. Shared-alphabet nested {u φ(u)^R}: same numbers by computation (`[EXPERIMENT ONLY]`).

### A.5 Counterexample: mixing depths
For the shared-alphabet languages with depths {2,3} together (k = 2; Öttl et al. mix 2, 3, 4), the trivial observer is **not** safe: e.g. a_1 and a_1a_1b_1 conflict (crossed), a_0 and a_0a_1b_1 conflict (nested); B_triv overgeneralizes on 3196/4095 (crossed) and 3553/4095 (nested) subsets. With the finite observer h_side (the A/B side pattern, truncated at length 6), the nested language becomes substitutable and is locked by 5 words; the crossed language stays non-substitutable (a_1a_0b_1 vs a_0a_0b_0) and overgeneralizes. `[EXPERIMENT ONLY]` (`code/a_mixed_depth*.py`). Whether **some** finite observer makes the mixed-depth crossed language substitutable with sublinear-in-|L| data is open.

### A5 adversarial items
- Scheduling layer = block-degree (Prop. A.4): reduction to a known measure. **Yes, reducible.**
- Exponential CFG gap: holds for a fixed operator (B_h). A structured learner with a slot-pairing prior generalizes crossed data with a CFG as well (the finite language is CF). **Learner-relative.**
- Correct dependency structure as input? No: B_h uses only strings (O0) plus h. But the A/B side split is visible in the stimuli by design (vowel classes), so this is O0 in the AGL setting.
- Ranking reversal by linearization: none at the scheduling layer (A.1); total reversal at the CFG layer (A.2 vs A.3).

---

<!-- FILE: 05_B_MINIMAL_OBSERVATION.md -->

# 05 — Candidate B (07 Minimal Observation): observer granularity and learning

## First-round dossier

**(1) 問題。** 文法カテゴリーをどこまで細かく分けるべきか（syncretism、活用クラス、一致素性）。形態学習では Paradigm Cell Filling Problem と低条件付きエントロピー（Ackerman–Malouf 2013, `[UNVERIFIED]` 本文未取得）が直接の説明を与える。

**(2) 実例。** 今回、R_{m,q} の衝突構造（p_s a_i a_j と rigidity witness p_s a_i z_{s,i}：行ごとに一つの「固定された」語）を持つ実在のパラダイムを一次資料から特定できなかった。候補（格 × 数の syncretism）を考えたが、R_{m,q} の本質は「接頭辞 p_s ごとに a_i の後に**その行専用の新記号** z_{s,i} が来る」ことで、これは行ごとに異なる不規則形（suppletion）が全セルに一つずつある状況に当たる。そのような完全な表は見つかっていない（未探索ではなく、構造上きわめて特殊）。

**(3) 仮定と結論。** 07 の結果は固定 CFG constructor について、有限族 R_{m,q} 上で exact。原稿 Discussion が自然な無限族への拡張を open と明記。

**(4) 競合理論。** 低条件付きエントロピー、principal parts、類推（nearest neighbour）。いずれも「観測の粒度を学習器が選べる」モデルで、細かい観測を無視できる学習者では単調性が成り立つ（07 自身の monotonicity 定理の裏返し）。

**(5) 橋渡し。** 形態素性ラベル（UniMorph）を observer とみなすと、ラベルは語形から独立な oracle（O5）になる。表層のみ／ラベル付き／構文付きの三条件を分ける必要。

**(6) 検証可能な差。** 「最小の安全 observer は最適ではない」は**固定 constructor の inductive bias** の性質。情報を無視できる学習者では消える（依頼書 B4 の負の対照がそのまま成立）。

**(7) 急所。** B4：粗い observer を学習者が選べるモデルで、選択コストを計上しても過剰分類が不可避になる条件。

**(8) 反例。** 任意の学習者は細かい観測の情報を捨てられるので、learner-independent な主張にはならない。X_{k,r} の CFG/MCFG 分離は A と同一資産（二重計上しない）。

**第一次評価**：L0（R_{m,q} は人工）、L1（カテゴリー粒度との類似のみ）。実在現象への全仮定の成立は見込みが低い。潜在 38。**上位2候補に入れない。**

## 未実施
B1–B5 の証明・UniMorph の取得は、第一次選抜で落ちたため実施していない（未評価）。

---

<!-- FILE: 06_C_REGULAR_SKELETONS.md -->

# 06 — Candidate C (02-v5 + 02-v3): local constraints and global counting

## Part I — First-round dossier

**(1) 問題。** 音韻の局所/長距離制約の計算的性質（下正則階層：SL, SP, TSL）と、それらが学習可能性に与える影響（Heinz et al. 2011：固定 tier なら string extension learner で同定可能）。統語の交差依存は Shieber の像 a^m b^n c^m d^n（正則な骨格 ∩ 計数条件）を生む。

**(2) 実例。** 肯定例：長距離異化（tier {l,r}）、子音調和（禁止 lr, rl）、母音調和（透明・不透明母音、Heinz et al. 2011 の定式化）。対照：局所（SL）制約、強勢の頂点性。統語：Shieber の像。

**(3) 仮定と結論。** 02-v5 主定理は、S_R ∈ LECom、膜所属が (ρ_R, N_ℓ) のみに依存、typing が (c_Σ, b_ℓ, ρ_R) を細分、L が (f,s)-tuple-substitutable、の全てを要する。結論は τ の多項式性。**計数条件がなければ τ は定数（原稿 l.1182）**。

**(4) 競合理論。** 下正則音韻論（Heinz, Rogers, Lambert, Graf）：制約クラスごとの学習可能性はすでに string extension で与えられている。

**(5) 橋渡し。** 制約の DFA → 最小化 → 変換半群 → 各局所モノイド eSe の冪等元の可換性。tier 制約は E_T^{-1}(S)（**消去射影の逆像**）。

**(6) 検証可能な差。** 「同程度の局所距離・記述長の制約でも、骨格の代数で大域依存と組み合わせた代表長が違う」には下界が必要（02-v5 は十分条件のみ）。

**(7) 急所。** C-N：**中立（透明）文字を持つ言語では構文半群が単位元を含むので、LECom ⇔ 構文モノイド全体で冪等元が可換（ECom）**。したがって透明要素を持つ長距離制約は、順序に感応するかどうかで LECom に入るか否かが分かれる（予想、第二段で計算と証明）。tier 射影は 02-v5 rem:projections の「消去射影」そのもの。

**(8) 反例・失敗条件。** (i) 音韻制約は単独では正則で、主定理の結論は自明（τ 定数）。計数条件と組み合わさる自然な音韻現象がなければ、C の言語学的意義は仮定の分類（L2）で止まる。(ii) Shieber の計数像は証明技法の産物で、元の現象はコピー型。(iii) LECom 外は「方法の限界」で下界ではない。

**第一次評価**：L1–L2 見込み（制約の分類は一次資料から独立に実行可能）。潜在 50。

## Part II — Focused exploration (after prereg commit d7f267f3)

### 日本語要約
1. **C1 census（事前登録 HC2 の全方向予測が的中）**：一次文献の型の制約 13 件＋Shieber の骨格を DFA と述語の二つの独立実装で計算（全件で構文半群のサイズと全判定が一致）。局所制約（*ab、語末無声化、次末強勢）は LT ⊆ LECom。順序に依らない共起制約（対称的同化、母音調和、透明母音つき調和）と強勢の義務性・頂点性は可換 ⇒ LECom。**透明要素を持ち順序に感応する制約（ラテン語型の非対称異化、不透明母音つき調和、「s の後に ʃ が来ない」型の SP）は LECom 外**。対称異化（Heinz et al. 2011 の LD）は |T|=2 なら LECom、**|T| ≥ 3 なら LECom 外**。
2. **補題 C.N [PROVED; 初等的、おそらく folklore]**：中立文字があると構文半群 = 構文モノイドなので LECom ⇔ ECom。02-v5 自身の最小例 (b) はこの特別な場合。
3. **定理 C.T [PROVED IN THIS RUN]**：tier 射影の逆像 L = E_T^{-1}(K)（tier 外の文字が少なくとも一つ）について、S_L ∈ LECom ⇔ M_K ∈ ECom。**tier 射影は「局所モノイドの条件」を「モノイド全体の条件」に変える**。これが 02-v5 rem:projections（消去射影）の言語学的な実体である。
4. **系 C.T′ [PROVED IN THIS RUN]**：TSL₂（境界因子なし）で、(i) 異なる tier 文字の隣接を全て禁止（調和・同化）⇒ LECom、(ii) a ≠ b で aa, ab, ba 許可・bb 禁止（ラテン語型の非対称異化）⇒ LECom 外、(iii) 同じ文字の隣接を全て禁止（OCP 型の対称異化）⇒ |T| = 2 で LECom、|T| ≥ 3 で LECom 外。
5. **HC3**：Shieber の骨格 w a*b* x c*d* y は LT（|S| = 20）で LECom。像 {w a^m b^n x c^m d^n y} は 02-v5 主定理の全仮定を満たす（命題 C.S）。ただし計数像は証明技法の産物で、元の現象（格の列と動詞の列の一致）は計数条件ではない。
6. **決定的な限界**：音韻制約は単独では正則で、02-v5 の結論は計数条件がなければ自明（τ 定数、原稿 l.1182）。自然な音韻現象で非正則な計数条件と組み合わさるものは見つからない（Kaplan–Kay の正則性）。したがって C の成果は「定理の仮定の言語学的分類」（L2）であり、**人間言語についての新しい予測（L3）を生まない**。数学的には「消去射影」の open problem（rem:projections）に、TSL という自然な動機と正確な境界（定理 C.T）を与えた。

### C.N Neutral letters
**Lemma C.N.** Let L ⊆ Σ* be regular, η: Σ* → M_L its syntactic morphism, S_L = η(Σ⁺). If some letter c satisfies η(c) = 1, then S_L = M_L and S_L ∈ LECom ⇔ M_L ∈ ECom (all idempotents of M_L commute).
*Proof.* η(c) = 1 gives 1 ∈ S_L, hence S_L = M_L. (⇒) e = 1 is an idempotent of S_L and 1·S_L·1 = M_L, so its idempotents commute. (⇐) every eS_Le is a submonoid whose idempotents are idempotents of M_L. ∎
`[KNOWN in substance]`: neutral letters are a classical device (Barrington et al. 2005); the lemma is a one-line observation. 02-v5 ex:minimal(b) is the case L = Σ*aΣ*bΣ* over {a,b,c}.

### C.T Tier projections
**Theorem C.T.** Let T ⊊ Σ, E_T: Σ* → T* the erasing projection, K ⊆ T* regular and L = E_T^{-1}(K). Then M_L ≅ M_K, every letter of Σ∖T is neutral for L, and S_L ∈ LECom ⇔ M_K ∈ ECom.
*Proof.* E_T is a surjective monoid morphism, so u ≡_L v ⇔ E_T(u) ≡_K E_T(v) (contexts of L map onto contexts of K, and every context of K lifts). Thus η_L = η_K ∘ E_T, M_L = M_K, and for c ∉ T, η_L(c) = η_K(ε) = 1. Apply Lemma C.N. ∎
**Remark.** K itself (over T, no neutral letter) may be locally testable — e.g. "no ll" over {l,r} is SL₂ — while L is outside LECom. This is the exact mechanism by which erasing projections (02-v5 rem:projections) leave the scope of Theorem B.

**Corollary C.T′ (TSL₂ without boundary factors, at least one off-tier letter).** Let F ⊆ T×T be the forbidden tier pairs and K = {p ∈ T* : no factor of p is in F}.
 (i) If F ⊇ {(a,b) : a ≠ b} (agreement/harmony), M_K is commutative, so S_L ∈ LECom.
 (ii) If there are a ≠ b with (a,a),(a,b),(b,a) ∉ F and (b,b) ∈ F, then S_L ∉ LECom.
 (iii) If F = {(a,a) : a ∈ T}: S_L ∈ LECom if |T| = 2 and S_L ∉ LECom if |T| ≥ 3.
*Proof.* For nonempty valid tier words p, membership of xpy depends only on validity of x and y, on (last(x), first(p)) and on (last(p), first(y)); so p ≡_K q whenever first and last letters agree. Write [a,b] for the class of valid words from a to b (it exists iff there is a walk a ⇝ b in the allowed graph G = T×T∖F), and 0 for the class of invalid words. Then [a,b][c,d] = [a,d] if (b,c) ∉ F and 0 otherwise.
 (i) Valid nonempty words are constant (a⋯a); [a,a][b,b] = 0 = [b,b][a,a] for a ≠ b, and everything else commutes trivially.
 (ii) e = [a,a] and f = [b,a] are idempotent ((a,a) ∉ F, and b→a, a→b are edges). ef = [a,a] (as (a,b) ∉ F) and fe = [b,a] (as (a,a) ∉ F). They are distinct: with the left context b, an a-initial valid word stays valid because (b,a) ∉ F, whereas a b-initial word becomes invalid because (b,b) ∈ F. Hence ef ≠ fe and M_K ∉ ECom; apply C.T.
 (iii) |T| = 2, T = {a,b}: valid words alternate; idempotents are 1, 0, [a,b], [b,a] ([a,a] is not idempotent since aa is forbidden); [a,b][b,a] = 0 = [b,a][a,b]. So ECom. |T| ≥ 3 with distinct a, b, c: e = [a,b], f = [a,c] are idempotent (b→a, c→a are edges); ef = [a,c] = f since (b,a) ∉ F, fe = [a,b] = e since (c,a) ∉ F; e ≠ f because the right context b accepts c-final words (c,b) but rejects b-final words (b,b). So ef ≠ fe. ∎
*Check.* `code/c_tsl_families.py` reproduces (i) for |T| = 2,3,4, (ii) for |T| = 2,3, (iii) for |T| = 2,3,4.

**Linguistic reading (L2 only).** OCP-type dissimilation over three or more tier classes (e.g. place classes in root co-occurrence restrictions) and asymmetric dissimilation (Latin type) are outside LECom when vowels are transparent; harmony/agreement and two-class dissimilation are inside. This is a classification of the **hypotheses** of 02-v5, not of learnability: for these regular constraints alone 02-v5's conclusion is trivial, and LECom-failure is a limit of the decoration method, not a lower bound.

### C.S Shieber's image
**Proposition C.S.** Let R = w a*b* x c*d* y over Σ = {w,a,b,x,c,d,y} and L = {w a^m b^n x c^m d^n y : m,n ≥ 0}. Then S_R is locally testable (hence in LECom), membership in L depends only on (ρ_R(z), N_1(z)), and L is (2, s)-tuple-substitutable for s = ρ_R (hence for every s ⪯ (c_Σ, b_ℓ, ρ_R) refining it); L is a 2-MCFL. So 02-v5 thm:main applies.
*Proof.* LT: computed (census, both implementations; |S_R| = 20). Membership: z ∈ L iff z ∈ R and #a(z) = #c(z), #b(z) = #d(z). Substitutability: let x, y be d-tuples (d ≤ 2) with s^{(d)}(x) = s^{(d)}(y) and a common accepting context E. For any context F, ρ_R(F[x]) = ρ_R(F[y]) because ρ_R is a morphism and the components have equal ρ_R-values. Acceptance by E gives δ(x) := (#a−#c, #b−#d)(x) = −δ(E) = δ(y). Hence F[x] ∈ L ⇔ F[y] ∈ L. ∎ The 2-MCFL part is standard.
**Limit.** Shieber's image arises from intersecting with a*b*⋯ ; the underlying Swiss German pattern is a case-sequence match (copy type), whose membership is not a function of bounded factor counts and a regular type — we did not prove this formally; `[CONJECTURE]`. So C.S is L1–L2 for a proof artifact, not for the phenomenon.

---

<!-- FILE: 07_D_SCL_COMPRESSION.md -->

# 07 — Candidate D (03 SCL compression): arity hierarchies of grammatical features

## First-round dossier

**(1) 問題。** 一つの構成素の代入に必要な素性と、離れた複数構成素の同時代入に必要な素性はいつ違うか（複数の一致、協調）。

**(2) 実例。** 一次資料から「単独の置換は安全だが二項の同時置換で不適格」となる例を固定できていない。二項依存の存在自体は一致理論で説明済み。

**(3) 仮定と結論。** 三分法 ch(V) ∈ {1,2,∞} は**擬多様体全体での一様**高さ。個別の正則言語では cmp_f は有界単調で必ず安定する。

**(4) 競合理論。** 素性文法・unification（同時一致は素性の共有で表現される）。

**(5)–(6) 橋渡しと差。** 第一次選抜の段階で次の否定的命題を得た（自明に近いので第二段に回さず、ここで証明する）。

**Proposition D.0 [PROVED IN THIS RUN; immediate corollary of 03 global:thm:structural + trichotomy].** Let L be a regular language whose syntactic monoid M_L is neither commutative nor completely regular. Then the pseudovariety V(M_L) generated by M_L has ch(V(M_L)) = ∞.

*Proof.* V(M_L) contains a noncommutative monoid (M_L) and a non-completely-regular monoid (M_L). By 03 global:thm:structural, V(M_L) ⊇ V_ab, hence M_ab ∈ V(M_L), and by global:thm:trichotomy ch(V(M_L)) = ∞. ∎

**Corollary D.0′.** 音韻論の局所制約（例：*NC̥、語末無声化、*ll on tier）の構文モノイドは、順序に依存する（非可換）かつ零元を持ち非正則な元を含む（非 CR）のが普通である。それらが生成する擬多様体の高さは全て ∞ で、三分法は自然な制約を区別しない。区別されるのは可換な制約（順序に依らない調和：「s と ʃ が共起しない」等、高さ1）だけ。
（「非 CR」の確認：任意の非空語集合 L ≠ Σ* で禁止因子を持つ SL 制約は零元 0 を持ち、禁止因子を含まない文字 a で a² ≠ a となるものがあれば非正則元。個別の制約での確認は 06_C の census コードで M_L の可換性・CR 性を同時に出力する。）

**(7) 急所。** 残るのは個別言語の cmp_f 列（NP 困難）の計算と、高さ1境界（CR 内）。後者は CR（完全正則）モノイドで、零元を持つ非自明な音韻制約は CR でないため、**自然な制約が CR の未解決領域に入る見込みはない**。

**(8) 反例。** 擬多様体レベルの不変量は、上の D.0 により自然な制約族では退化する。

**第一次評価**：L0–L1。三分法は言語学的に退化（D.0）。潜在 30。**上位2候補に入れない。** 個別 cmp_f の計算（D1）は未実施。

---

<!-- FILE: 08_E_CONTEXT_KERNEL_PROSODY.md -->

# 08 — Candidate E (09 Typed FCP–FKP): context vs kernel presentations and prosody

## First-round dossier

**(1) 問題。** Hyman (2006)：stress accent の定義的性質は obligatoriness、culminativity は定義的でない（abstract）。両性質は独立に組み合わさる（二次資料）。

**(2) 実例。** 語の音節列上の主強勢の分布（一次資料は Hyman 2006、van der Hulst）。09 の L_n は「根から葉への全経路がちょうど n 個の構成子を通る二分木項」で、標識 ⟬·⟭ は単項構成子（二分節点の代わりに置かれる）。**音節列上の強勢とは対象が違う。**

**(3) 仮定と結論。** 09 Remark（prop:culminative）：ちょうど一つの標識では全語が長さ ≥ 3·2^{n−1} なので、kernel も untyped context も長い証人を要し gap が消える。証明は最小語長だけを使う（01_ASSET §5）。

**(4) 競合理論。** 有限状態の韻律モデル（強勢パターンは正則、Heinz の stress typology の下正則分析）。

**(5) 橋渡しと急所 E1（第一次選抜で証明）。**

Setting. Syllable alphabet Σ = {σ, ś} (unstressed / primary-stressed). Define
L^{≥1} = Σ*śΣ* (obligatory), L^{≤1} = σ*(ε + ś)σ* (culminative), L^{=1} = σ*śσ* (both), L^{any} = Σ*.

**Proposition E.1 [PROVED IN THIS RUN; elementary].** Each of L^{≥1}, L^{≤1}, L^{=1} (restricted to Σ⁺) has a CFG with 2 nonterminals and right-hand sides of length ≤ 3 that has the strong 1-FKP with one kernel word of length 1 per nonterminal and the strong 1-FCP with one context of total length ≤ 1 per nonterminal. Closures are taken relative to the respective language; D(x) = {(u,v) : uxv ∈ L}; K^{▷◁} = {x ∈ Σ⁺ : D(x) ⊇ ⋂_{k∈K} D(k)}; C^{◁} = {x ∈ Σ⁺ : C ⊆ D(x)}.

*Proof.* 
(=1) U → σ | σU, S → ś | Uś | śU | UśU. L(U) = σ⁺, L(S) = L^{=1}. Kernel of U = {σ}: D(σ) = {(u,v): uv has exactly one ś}; (u,v) = (ε,ś) ∈ D(σ), and if x contains ś then xś ∉ L, so x is not in the closure; every x ∈ σ⁺ keeps the count, so {σ}^{▷◁} = σ⁺. Context of U = (ε,ś): xś ∈ L ⇔ x ∈ σ⁺. Kernel of S = {ś}: D(ś) = {(u,v): uv ∈ σ*}; x is in the closure iff uxv ∈ L for all u,v ∈ σ*, iff x ∈ L^{=1}. Context of S = (ε,ε).
(≤1) U as above; S → U | ś | Uś | śU | UśU, L(S) = L^{≤1}∩Σ⁺. Kernel {σ} for U: D(σ) = {(u,v): uv has ≤ 1 ś}; (ε,ś) ∈ D(σ) excludes every x containing ś. Context (ε,ś) for U: xś ∈ L^{≤1} ⇔ x ∈ σ⁺. Kernel {ś} for S: D(ś) = {(u,v): uv ∈ σ*}, closure = L^{≤1}∩Σ⁺. Context (ε,ε).
(≥1) X → σ | ś | σX | śX (L(X) = Σ⁺), S → ś | Xś | śX | XśX. Kernel {σ} for X: D(σ) = {(u,v): uv contains ś}, every x ∈ Σ⁺ is in the closure. Context (ε,ś) for X: xś ∈ L^{≥1} for every x. Kernel {ś} for S: D(ś) = Σ*×Σ*, closure = {x: ∀u,v, uxv ∈ L^{≥1}} = L^{≥1}. Context (ε,ε). ∎

Mechanical check (bounded, not a proof of the infinite statement): `code/e_prosody_check.py` recomputes L(G,A), the kernel closures and the context closures on all words of length ≤ 9 with contexts |uv| ≤ 9, and confirms equality for all six nonterminals of each grammar.

**Interpretation.** 音節列上の義務性・頂点性・その両方は、文脈提示でも核提示でも長さ ≤ 1 の証人で済む。09 の指数 gap は (i) 二分木の項という対象、(ii) 一語削除（capture）、(iii) 最小語長の指数性から来ており、**標識の個数制約そのものからは来ない**。E1 が求めた「最小語長を統制した比較で残る差」は、統制すると消える。

**(6)–(8)。** 識別予測：なし。反例：上の E.1 自体が、語韻律の自然なモデルで 09 の gap が生じない反例。

**第一次評価**：L1（類推）止まり、E.1 により韻律への接続は否定的。潜在 20。**上位2候補に入れない。** E2–E5 は未実施（E5 は E1–E4 で必要性が出た場合のみと依頼書が定める）。

---

<!-- FILE: 09_PREREG.md -->

# 09 — Pre-registration

## Part 1 — First-round selection (fixed and committed before any top-2 computation)
Date: 2026-12-05 (JST). Commit: the commit that adds this file together with 04–08 Part I.

### 1.1 Criteria (fixed in advance, same for all five)
(a) An independently fixed linguistic object exists in a primary source (not a restatement in the author's terms).
(b) The existing theorem's hypotheses can plausibly be checked on that object (L2 reachable this round).
(c) There is a concrete mathematical crux beyond restating the asset.
(d) A distinguishing prediction against the strongest competitor is at least formulable.
(e) The strongest counterexample does not already kill the bridge.

### 1.2 First-round scores (0–100; potential = if the stated next theorem + check succeed)
| 候補 | (a) | (b) | (c) | (d) | (e) | L 見込み | 潜在 | 選抜 |
|---|---|---|---|---|---|---|---|---|
| A 06 | ✓ Öttl et al. の AGL 言語、Shieber | ✓（有限断片） | ✓ 入れ子線形化、共有字母 | △ 学習器モデルの棄却まで | △ 共有字母で崩れる可能性 | L2–L3 | 60 | **1位** |
| C 02-v5 | ✓ Heinz et al. 2011 の制約 | ✓ DFA の計算 | ✓ 中立文字補題、TSL と LECom | ✗ 下界がない | △ 計数条件がないと結論が自明 | L2 | 50 | **2位** |
| B 07 | ✗ 実在のパラダイムを固定できず | ✗ | △ | ✗ | ✗ learner-independent でない | L0–L1 | 38 | 落選 |
| D 03 | ✗ | △ | ✗ D.0 により退化 | ✗ | ✗ | L0–L1 | 30 | 落選 |
| E 09 | ✓ Hyman 2006 | ✓ | ✗ E.1 により gap は韻律から来ない | ✗ | ✗ E.1 自体が反例 | L1 | 20 | 落選 |

A と B は X_{k,r} を共有する。共有資産は A 側で一度だけ数える。

## Part 2 — Hypotheses for the top-2 (fixed before running the top-2 code)

### Candidate A
- **HA1 (scheduling under nested linearization).** For the mirror skeleton A_1…A_r B_r…B_1, the required-terminal colour word is c·c^R and d_j^{nest} = 2 r_j(c) − 1[c_m = j]; hence d_j^{nest} ≤ d_j^{cross} for every j, with strict inequality iff c_m = j ≠ c_1. Falsified by any block configuration violating the formula (brute-force over all colourings, r ≤ 7, t ≤ 4, by an independent interval-cover search).
- **HA2 (CFG constructor, nested positional fragment).** For N_{k,r} = {a_{1,i1}…a_{r,ir} b_{r,ir}…b_{1,i1}} the fixed CFG constructor B_triv has a characteristic sample of size 1 + r(k−1) (linear), in contrast to k^r for X_{k,r}. Falsified if L(B_triv(C)) ≠ N_{k,r} for the explicit sample C for some small (k,r) with k ≤ 3, r ≤ 4.
- **HA3 (shared alphabet).** For the shared-alphabet languages used in AGL (crossed {u φ(u)} and nested {u φ(u)^R}, u ∈ A^r, fixed r), the CFG constructor still fails to generalize on the crossed language from any proper subsample; on the nested language it generalizes. Pre-registered direction: **no prediction on the crossed side** (treated as an open question to be decided by computation: we report whichever outcome occurs); nested side predicted to generalize.
- Unit: languages with k ∈ {2,3}, r ∈ {2,3,4} (shared: |A| ∈ {2,3}). Exhaustive where feasible; otherwise stated bound.
- Human data: no raw data. Only qualitative comparison with the published direction of effects (Öttl et al. 2015: no difference; de Vries et al. 2012: crossed ≥ nested at 3 dependencies). This is **not** pre-registered as a test of a new prediction, because the comparison was known to us before computation.

### Candidate C
- **HC1 (neutral letter lemma).** If L has a letter c with c ≡_L ε, then S_L ∈ LECom ⇔ M_L ∈ ECom. (Proof, plus mechanical check.)
- **HC2 (census).** Constraint set fixed now from Heinz et al. (2011) and standard textbook patterns, before computing: 
  1. *NT local (SL2: forbid adjacent "nt̥"-type pair; abstracted as forbid factor ab over {a,b,o}) 
  2. word-final devoicing (SL2 with right boundary: forbid D⋉) 
  3. long-distance assimilation, symmetric (tier {l,r}, forbid lr, rl; transparent o) 
  4. long-distance dissimilation, symmetric (tier {l,r}, forbid ll, rr; transparent o) — Heinz et al. 2011 
  5. long-distance dissimilation, asymmetric (tier {l,r}, forbid ll only; transparent o) — Latin-type 
  6. vowel harmony without neutral vowels (tier {i,u}, forbid iu, ui; consonant c transparent) 
  7. vowel harmony with a transparent vowel e (as 6, e off-tier) 
  8. vowel harmony with an opaque vowel e (tier {i,u,e}, forbid iu, ui; e starts a new domain) 
  9. obligatory stress (≥1 ś), 10. culminative (≤1 ś), 11. both (=1 ś) 
  12. penultimate stress (exactly one ś, on the penult; SL with boundaries)
  13. SP: no s before ʃ (forbid subsequence sʃ; transparent o) — directional sibilant pattern
  Prediction (pre-registered): constraints with **no transparent letter** (1, 2, 12) lie in LT ⊆ LECom; **content-only** (symmetric co-occurrence) constraints (3, 6, 7) are commutative ⇒ LECom; order-sensitive constraints with a transparent letter (5, 8, 13) lie **outside** LECom; 4 is uncertain (no pre-registered direction); 9–11 commutative ⇒ LECom.
  Falsification: any computed classification contradicting a directional prediction.
- **HC3 (Shieber image).** The skeleton w a* b* x c* d* y has syntactic semigroup in LECom (predicted: yes, it is locally testable). Whether a^m b^n c^m d^n satisfies the remaining hypotheses of 02-v5 (tuple-substitutability under s ⪯ (c, b_ℓ, ρ_R)) is checked by bounded computation; no pre-registered direction.

### Statistics
No statistical tests are run (no human data). All computations are exhaustive within stated bounds; no seeds needed (deterministic enumeration order).

## Change log
- 2026-12-05 (after Part 2 commit d7f267f3; implementation fixes, hypotheses unchanged):
  - c_census.py constraint 12 (penultimate stress): the hand-written DFA accepted "sS"; detected because the predicate-only implementation disagreed (sizes 5 vs 6). DFA corrected; verdicts unchanged (LT, LECom).
  - c_census.py: implementation 2 bounds for the 7-letter Shieber skeleton raised from (W,C) = (4,2) to (3,3) because (4,2) under-separated (16 vs 20 elements). After the change both implementations agree.
- Exploratory (NOT pre-registered): mixed-depth languages (a_mixed_depth*.py) and TSL family checks (c_tsl_families.py) were added after seeing the HA2/HA3 and HC2 results.
- The comparison with published human results (Öttl et al. 2015; de Vries et al. 2012) was known before computation and is not a pre-registered test.

---

<!-- FILE: 10_EXPERIMENT_RESULTS.md -->

# 10 — Experiment results (reproductions, independent implementations, synthetic vs real)

全て決定的な列挙（乱数なし）。人間データは取得していない。**全て合成・計算実験であり、人間の学習についての実証ではない**。

## R-A1 Scheduling formula, crossed vs nested（`code/a_scheduling.py`）
- 実装1：式 d_j = 2r_j(c) − 1[c_1=c_m=j]（交差、06 の再現）／2r_j(c) − 1[c_m=j]（入れ子、HA1）。
- 実装2：中立位置の全ラベル付けを列挙して各色の区間数の最小ベクトルと共通 fan-out の最小値を求める（式を使わない）。
- 結果：r ≤ 6, t ≤ 3 で 6,804 例、r ≤ 7, t ≤ 4 で 88,968 例、全て一致。全例で入れ子 ≤ 交差（成分ごと）。共通 fan-out が入れ子で真に小さい彩色は 6,576/44,484。
- 06 の既知値の再現：交差の rank-4 マッチング (2,2), (3,2), (4,4) を再現（06 cor:matching-scheduling-vectors と一致）。入れ子線形化では (2,1), (3,2), (4,3)。
- HA1：**成立**。

## R-A2 CFG constructor on crossed/nested fragments（`code/a_run_cfg.py`, `code/a_exhaustive_crossed.py`）
| 言語 | (k,r) | CE 代入可能（自明 observer） | 星型標本 1+r(k−1) の生成数 / |L| | 最小特徴標本（網羅） |
|---|---|---|---|---|
| 位置付き交差 X_{k,r}（07 の再現） | (2,2),(2,3),(3,2),(2,4),(3,3) | 全て真 | 標本そのものだけ（3/4, 4/8, 5/9, 5/16, 7/27） | 4=|L|, 8=|L|（(3,2),(2,4) は探索上限内で見つからず＝|L| と整合） |
| 位置付き入れ子 N_{k,r} | 同上 | 全て真 | 全て |L|（4/4, 8/8, 9/9, 16/16, 27/27） | 3, 4, 5, 5（= 1+r(k−1)） |
| 共有字母交差 {uφ(u)} | 同上 | 全て真 | 標本そのものだけ | 4, 8 |
| 共有字母入れ子 {uφ(u)^R} | 同上 | 全て真 | 全て |L| | 3, 4, 5, 5 |
- 網羅：共有字母交差の全部分集合（(2,3): 255、(3,2): 511、(3,2) 重複なし: 63、(2,4) の |K|≤6: 14,892）で L(B(K)) = K。位置付き交差 (2,3) も同じ（07 定理の再現）。入れ子は 255 中 188 の部分集合で汎化。
- HA2：**成立**。HA3：交差側は「汎化しない」（事前登録では方向なし）、入れ子側は予測どおり汎化。
- 07 の数値の再現：X_{k,r} の CFG 最小特徴標本 = k^r を (2,2),(2,3) で網羅的に再現。

## R-A3 Mixed depths（`code/a_mixed_depth.py`, `code/a_mixed_depth_typed.py`）— 事前登録外（探索的）
- 深さ{2,3}、k=2、共有字母。自明 observer：交差・入れ子とも**代入可能でない**、全標本でも過剰汎化。
- 側パターン observer：入れ子は代入可能・5語で locking、交差は代入可能でなく過剰汎化（4095 部分集合中 2268）。
- **探索的発見**であり事前登録された検定ではない。

## R-C1 Census（`code/c_census.py`、出力 `code/c_census_output.txt`）
- 実装1：手書き DFA → 到達可能部分 → Moore 最小化 → 変換半群。実装2：述語のみから有界 Myhill 合同（語長 ≤ 5、文脈 |x|,|y| ≤ 3；7文字の Shieber 骨格は語長 ≤ 3、文脈 ≤ 3）。
- **一致：14 件全てでサイズ・全判定が一致**。途中経過：初回実行で (12) 次末強勢の DFA に誤り（"sS" を受理していた）があり、実装2との不一致で検出、DFA を修正（09_PREREG 変更履歴）。Shieber 骨格は実装2の境界が小さすぎて 16 対 20 で不一致、境界を (3,3) に上げて一致。

| # | 制約 | |S| | 中立文字 | 可換 | LT(LSl) | LECom | 事前登録の予測 | 結果 |
|---|---|---|---|---|---|---|---|---|
| 1 | SL₂ *ab | 5 | 無 | 否 | 真 | 真 | LECom | ✓ |
| 2 | 語末無声化 | 2 | 無 | 否 | 真 | 真（LG も真） | LECom | ✓ |
| 3 | 対称同化 *lr,*rl | 4 | 有 | 真 | 真 | 真 | LECom | ✓ |
| 4 | 対称異化 *ll,*rr（HRT 2011） | 6 | 有 | 否 | 否 | **真** | 方向なし | — |
| 5 | 非対称異化 *ll（ラテン語型） | 6 | 有 | 否 | 否 | **偽** | 外 | ✓ |
| 6 | 母音調和 | 4 | 有 | 真 | 真 | 真 | LECom | ✓ |
| 7 | 透明母音つき調和 | 4 | 有 | 真 | 真 | 真 | LECom | ✓ |
| 8 | 不透明母音つき調和 | 11 | 有 | 否 | 否 | **偽** | 外 | ✓ |
| 9 | 義務性 ≥1 | 2 | 有 | 真 | 真 | 真 | LECom | ✓ |
| 10 | 頂点性 ≤1 | 3 | 有 | 真 | 否 | 真 | LECom | ✓ |
| 11 | =1 | 3 | 有 | 真 | 否 | 真 | LECom | ✓ |
| 12 | 次末強勢 | 6 | 無 | 否 | 真 | 真 | LECom | ✓ |
| 13 | SP s…ʃ 禁止 | 5 | 有 | 否 | 否 | **偽** | 外 | ✓ |
| HC3 | Shieber 骨格 | 20 | 無 | 否 | 真 | 真 | LECom | ✓ |
- HC2：**全ての方向予測が成立**。HC1：補題 C.N の証明と、中立文字を持つ全制約で「LECom ⇔ ECom_of_S」が計算でも成立。
- `code/c_tsl_families.py`：系 C.T′ の (i)(ii)(iii) を |T| = 2..4 で再現。

## R-E1 Prosody FCP/FKP（`code/e_prosody_check.py`）
- 命題 E.1 の三文法（6 非終端）について、長さ ≤ 8（文脈 ≤ 8）の有界検査で kernel 閉包・context 閉包 = L(G,A)。有界検査であり証明ではない（証明は 08）。

## 実データ
- 取得・解析した人間データ：**なし**。Öttl et al. (2015) と de Vries et al. (2012) は報告値を抽出ツール経由で読んだだけ（`[AUTO EXTRACTION]`）。
- 未取得：Öttl et al. の試行レベルのデータ、テスト項目リスト（新規組合せかどうか）。StressTyp2、UniMorph、UD。

---

<!-- FILE: 11_INTEGRATION_AND_PREDICTIONS.md -->

# 11 — Integration (I/II) and distinguishing predictions

## 1. 統合構想の採否
| 構想 | 条件 | 判定 | 理由 |
|---|---|---|---|
| I：06 + 07（構文構造の学習複雑性） | A と B が共に L2 以上 | **不採用** | B は L0–L1（実在のパラダイムで R_{m,q} の構造を固定できず）。A の数学的に新しい部分（A.2, A.3）は 07 の X_{k,r} 定理の延長で、06 の scheduling 層は block-degree に還元（A.4）。共通の X_{k,r} を二重に数えない |
| II：02-v5 + 03 + 02-v3（局所性と再帰の代数理論） | C と D が共に L2 以上 | **不採用** | D は D.0 により擬多様体レベルで退化。C は L2 だが結論が自明。三つの不変量（typing 像 / 骨格の半群 / pointed monoid 族）の間に自然な写像は見つけていない。共通点は「中立文字・tier があると局所条件が大域条件に化ける」という観察（C.T と D.0）だけで、統一理論を名乗る根拠にならない |

## 2. 識別予測の表（理論レベル、新しい人間データなし）
| # | 現象・設計 | 本ラウンドの予測 | 競合理論 | 識別可能か |
|---|---|---|---|---|
| PA1 | 固定深さ r の AGL（共有字母、A/B 字母が disjoint）、訓練は k^r 通りのうち一部 | 連続部分列の代入だけで汎化する学習器（07 CFG constructor）：入れ子は 1+r(k−1) 語から全組合せに汎化、交差は**見た組合せ以外に一切汎化しない**（定理 A.2, A.3） | 処理（DLT・局所性）は交差の方が易しいか差なしを予測。系列学習の一般機構は差なし | 学習器モデル間でのみ識別（「人間は CFG 代入学習器か」）。人間の AGL で交差の新規組合せへの汎化が chance 以上なら CFG 代入学習器は棄却。Öttl et al. の結果（差なし）はこの棄却と整合するが、新規性の確認ができないので**検証ではない** |
| PA2 | 同上、深さを混ぜた設計（Öttl et al. の実際の設計） | 自明 observer では両方とも過剰汎化（反例 A.5）。側パターン observer で入れ子のみ回復 | — | モデルの適用範囲の限界。予測ではない |
| PA3 | rank 4、二値 index、最小基数の訓練集合で crossing/nested/separated の critical matching を操作 | 06：crossing のみ locking しない（fan-out 2 学習器）。入れ子線形化でも閾値は同じ（系 A.1′） | block-degree（Kuhlmann）で同じ数値 | 識別不能（A.4 で同じ量） |
| PC1 | 透明要素を持つ長距離制約 | 順序感応（非対称異化、不透明母音、SP）と 3 類以上の OCP は LECom 外、調和と 2 類異化は内 | 下正則音韻論の分類（TSL, SP, SL） | 仮定の分類であって学習・処理の予測ではない。02-v5 の結論は正則制約単独では自明 |
| PE1 | 語の音節列上の強勢（義務性・頂点性） | 文脈・核とも長さ ≤ 1 の証人で済む（E.1） | — | 09 の gap は韻律から来ないという否定的結果 |

## 3. 検証条件（もし将来やるなら）
PA1 を本当に検証するには：(a) 固定深さ（例：r = 3）、(b) A/B 字母が disjoint、(c) 訓練に出ない組合せだけからなる文法的テスト項目と、同じ局所的手掛かり（最初・最後の対）を保つ非文法的項目、(d) 交差・入れ子を被験者間で比較。予測：CFG 代入学習器なら交差の新規項目は chance。人間参加者の実験は今回行わない（倫理審査・同意が必要な設計）。ただし、この検定で棄却されるのは著者自身の固定学習器であり、言語学の既存理論との識別ではない。

---

<!-- FILE: 12_FLAGSHIP_THEOREMS_AND_OBSTACLES.md -->

# 12 — Flagship theorems (T1–T3) and obstacles

## 最良候補 A（06/07 の X_{k,r} 系）
| 層 | 内容 | 状態 |
|---|---|---|
| T1 橋渡し | 07 の CFG 汎化不能定理は、Öttl et al. (2015) と同じ型の共有字母の交差断片（固定深さ、A/B 字母 disjoint）にそのまま成り立つ（定理 A.2）。入れ子では同じ学習器が線形データで locking（定理 A.3）。06 の scheduling は入れ子線形化でも閾値不変（定理 A.1）で、block-degree に還元（命題 A.4） | **得られた** `[PROVED IN THIS RUN]`。ただし深さ混合では仮定が崩れる（反例 A.5） |
| T2 説明 | 「連続部分列の代入による分布学習は、交差依存では深さ・語彙によらず組合せ汎化を完全に失い、入れ子では線形データで汎化する」という否定・肯定の対 | **得られた**（固定学習器について）。任意学習者には成り立たない（スロット対応を prior にもつ構造化学習器の反例） |
| T3 予測 | 既存の言語学理論と異なる予測 | **未達**。区別できるのは著者自身の学習器モデル間のみ。人間の AGL データ（差なし）は既知で、項目の新規性も未確認 |

**もし次の一つの定理が証明できれば何が分かるか。** 「深さを混ぜた交差言語（Öttl 型）に対して、どの有限 observer でも B_h は (a) 過剰汎化するか (b) |L| に比例するデータを要する」が証明できれば、連続代入型の分布学習器は**実際の実験設計そのもの**で交差を学べないことが言える。これは数学的には自然だが、言語学的には「人間は Clark–Eyraud 型の学習器ではない」という、誰も主張していない仮説の棄却にとどまる。**言語学的旗艦にはならない。**

## 候補 C
| 層 | 内容 | 状態 |
|---|---|---|
| T1 | 定理 C.T（tier 射影の逆像では LECom ⇔ tier モノイドが ECom）、系 C.T′、census（14 件、二実装一致） | **得られた** |
| T2 | 透明要素が局所モノイド条件を大域条件に変える、という一般命題 | 得られた（初等的） |
| T3 | なし。正則制約単独では 02-v5 の結論は自明 | **未達、原理的に困難** |

**次の数学的急所（C、数学プロジェクトとして）。** rem:projections の消去射影版：「K の tier 骨格が LECom（tier 上で）で、L = E_T^{-1}(K) ∩ 計数条件」の τ が多項式か。定理 C.T により、これは LECom の外の骨格を扱うことに等しい。02-v5 の Open な方向（LECom 外 + 計数条件）の、自然な動機を持つ部分問題である。**言語学的必要性はない**（自然な音韻現象に非正則計数条件がない）ので、TCS 側の数学課題として記録する。

## 主な障害（全候補に共通）
1. 既存定理の対象は**有限の人工族**（R_{m,q}, X_{k,r}, L_n）か、**結論が正則言語では自明**（02-v5）か、**擬多様体レベルで退化**（03）。
2. 学習の主張は全て**固定 operator** についてで、人間の学習者との対応は「その operator が人間のモデルである」という未支持の仮定を要する。
3. 言語学の既存理論（block-degree、下正則分類、DLT）がすでに同じ量を扱っている（A.4、C の分類）。

---

<!-- FILE: 13_ADVERSARIAL_AUDIT.md -->

# 13 — Adversarial audit

**同一 agent による自己監査であり、独立査読ではない。** 上位2候補（A, C）に 12 問、落選3候補には該当する問だけ。

| # | 問 | A | C |
|---|---|---|---|
| 1 | 説明する現象を仮定・oracle に含めていないか | conditional：AGL 言語の A/B 字母の分離（母音で可視）を前提にする。これは刺激の設計に実在するので oracle ではないが、自然言語の動詞群では NP/V の区別は語彙カテゴリー（O1）に依る | yes（部分的）：02-v5 の typing は ρ_R（制約そのもの）を細分する。制約を知っている学習器が前提 |
| 2 | 形式化は一次資料に基づくか | yes：Öttl et al. の言語定義（抽出経由）。ただし本文の逐語精読はしていない | yes：Heinz et al. 2011 の定式化（抽出経由）、ラテン語型・OCP 型は教科書的抽象化（自作の抽象化と明記） |
| 3 | 全仮定は成立するか、量化順序 | 固定深さでは yes（定理 A.2, A.3）。**実際の設計（深さ混合）では no**（反例 A.5） | yes（命題 C.S、census）。量化は「固定 R, ℓ, f に対し ∀G」を保持 |
| 4 | 既存理論で説明済みか | yes（部分的）：scheduling は block-degree（A.4）。交差非 CF は既知。新しいのは「有界深さでも連続代入学習器は汎化ゼロ、入れ子は線形」の対 | yes（部分的）：分類の軸（局所/長距離/透明要素）は下正則音韻論で既知。LECom との対応は `[UNVERIFIED NOVELTY]` |
| 5 | どの資源を説明しているか | 固定 operator の特徴標本の基数。処理・受容性とは別 | τ（代表長）＝特徴データ総長の上界の前提条件。学習の下界ではない |
| 6 | 固定学習器→任意学習者に一般化していないか | no（明記）。スロット対応を prior にもつ学習器は CFG でも交差を汎化 | no（LECom 外は方法の限界と明記） |
| 7 | 構成素・依存・カテゴリーを知るコストは計上したか | A/B の側パターンのみ使用（可視）。依存対応 φ は学習器は知らない（B_h は文字列のみ） | tier T の選択は所与（Heinz et al. も tier 既知で学習） |
| 8 | 表記・分解で結論が消える反例は | yes：深さ混合（A.5）。共有字母でも A/B 重複（de Vries 型）は未検査 | yes：中立文字を持たない書き方（tier 文字だけの言語）では同じ制約が LT になる（定理 C.T の注意）。**結論が表記（透明要素を字母に入れるか）に依存する** |
| 9 | LECom 外→指数下界、ch(V)=∞→個別言語無限、09 消失→簡潔性向上 の誤読 | 該当なし | no（明記） |
| 10 | 06・07 の二重計上、module-library 条件の一般化 | X_{k,r} は A で一度だけ。scheduling の rank-4 値は固定ライブラリの値として引用 | — |
| 11 | 事前登録・合成実験だけで人間を説明していないか | 事前登録は HA1–HA3 のみ。人間データの比較は事前登録外で、検証と呼ばない。深さ混合は探索的 | HC1–HC3 は事前登録。人間データなし |
| 12 | 誤り・未読・未検証を記録したか | yes：本文逐語精読なし、生データなし、最小性の一般証明なし | yes：census の DFA 誤り（次末強勢）を検出・訂正して記録 |

## 落選候補
- B：Q1 yes（UniMorph ラベルは O5 oracle になる）、Q6 yes の危険（07 の主張は固定 constructor）。実在のパラダイムを固定できず L0–L1。
- D：Q9 — ch(V)=∞ は一様な非有界性で個別言語の非有界性ではない、と明記。D.0 により自然な制約族では退化。
- E：Q9 — 09 の exactly-one で gap が消えるのは両側が長くなるため（簡潔性の向上ではない）。E.1 で韻律モデルでは gap 自体が生じない。

## 最強の反例
1. **反例 A.5（深さ混合）**：実際の AGL 設計では A の橋渡しの前提（代入可能性）が自明 observer で崩れる。A に効く。
2. **命題 A.4（block-degree への還元）**：06 の ordered scheduling 層の言語学的新規性を消す。A に効く。
3. **02-v5 の結論の自明性（計数条件なし）**：C の言語学的意義を仮定の分類に限定する。C に効く。
4. **命題 E.1**：E の韻律接続を否定。
5. **命題 D.0**：D の三分法の言語学的識別力を否定。

## 原稿への影響（原稿は変更しない）
- 06：rank-4 マッチングの閾値は入れ子線形化でも同じ（系 A.1′）。原稿の "nested order" が依存の線形化と混同されないよう注意（01 E-2）。scheduling 定理と block-degree の関係を述べると読者に親切。
- 07：thm:X-cfg-no-generalization は共有字母（A/B disjoint）に一般化できる（定理 A.2）。Discussion の「自然な無限族」問題に対して、深さ混合では代入可能性自体が崩れることが観察された（A.5）。
- 02-v5：ex:minimal(b) は補題 C.N の特別な場合。rem:projections の消去射影は TSL の tier 射影そのもので、定理 C.T がその効果を正確に述べる。
- 09：Remark culminative の言語学的類推は、語の音節列モデルでは成立しない（E.1）。原稿自身が "analogue" と書いており誤りではない。

---

<!-- FILE: 14_FINAL_VERDICT.md -->

# 14 — Final verdict

## 判定：**NO-GO — 実績 40 / 潜在 52 / 継続 20**（最良候補 A）
5候補のどれにも、独立した言語学的根拠と、既存の言語学理論と区別できる予測（L3）の両方は見つからなかった。数学的資産は保持し、Project #2 のこの方向（既存定理からの逆方向探索）を凍結する。

## 1. 比較表
| 候補 | 既存資産の成熟度 | 今回の新規成果 | 対応した実際の現象 | L 到達 | 最強の反例 | 残る数学的問題 | 実績 | 潜在 | 継続 | 判定 |
|---|---|---|---|---|---|---|---|---|---|---|
| A 06 OFET（+07 の X_{k,r}） | 高（大部の exact 定理群） | 定理 A.1（入れ子線形化）、A.2（共有字母で汎化ゼロ）、A.3（入れ子で線形）、命題 A.4（block-degree への還元）、反例 A.5（深さ混合） | 交差・入れ子依存（Öttl et al. 2015 の AGL 言語、オランダ語/ドイツ語の動詞群） | L2（固定深さ）、L3 は学習器モデル間のみ、L4 なし | A.5、A.4 | 深さ混合の交差言語で全有限 observer に対する下界 | 40 | 52 | 20 | NO-GO |
| C 02-v5 | 中（主定理は完成、射影は open） | 補題 C.N、定理 C.T、系 C.T′、命題 C.S、census 14件（二実装一致、事前登録予測全的中） | 長距離異化・調和・SP・強勢・Shieber 像 | L2 | 正則制約単独では結論が自明 | 消去射影（tier）＋計数条件 | 36 | 42 | 15 | NO-GO |
| B 07 | 中 | なし（第一次で落選） | なし | L0–L1 | 学習者非依存でない | B4 | 5 | 35 | 5 | NO-GO |
| D 03 | 高 | 命題 D.0（自然な制約では ch = ∞ に退化） | なし | L0–L1 | D.0 | CR 内の高さ1境界（言語と無関係） | 10 | 25 | 5 | NO-GO |
| E 09 | 中 | 命題 E.1（音節列の義務性・頂点性は長さ1の証人で済む） | 語韻律（Hyman 2006） | L1（否定的） | E.1 | 逆方向の gap（言語と無関係） | 12 | 18 | 5 | NO-GO |

点数は「今回証明・検証した実績」「次の旗艦定理と独立検証が成功した場合の潜在」「次ラウンドの妥当性」で、成功確率ではない。既存数学の大きさは実績に入れていない。B の X_{k,r} 部分は A で一度だけ数えた。

ルーブリック内訳（A）：根本問題への貢献 30 中 10（交差/入れ子の学習という実在の問いに触れたが既存理論との識別なし）／具体的現象・識別予測 25 中 9（独立に固定した AGL 言語で仮定を検証、予測は学習器間）／数学的深さ 20 中 9（定理は正しいが初等的）／新規性 15 中 6（A.2, A.3 は `[UNVERIFIED NOVELTY]`、A.4 は既知への還元）／実行・検証 10 中 6（網羅計算、二実装）＝ 40。

## 2. 最も有力な橋渡し定理
**定理 A.2 + A.3（対）**：A/B 字母が互いに素な固定深さ r の断片について、07 の CFG constructor（任意の有限 observer）は交差 {uφ(u)} で L(B_h(K)) = K（汎化ゼロ）、入れ子 N_{k,r} では 1+r(k−1) 語で locking。既知：07 thm:X-cfg-no-generalization（位置ごとに別字母の交差のみ）。新規：共有字母への拡張、入れ子での線形標本、深さ混合での崩壊。仮定：固定深さ、A/B 可視、固定 operator。

## 3. 最も強い反例
反例 A.5：Öttl et al. と同じく深さを混ぜると、自明 observer で交差も入れ子も代入可能性を失う。側パターン observer で入れ子のみ回復。A の橋渡しを実際の実験設計に適用できない。

## 4. 説明したこと・仮定したこと・説明できなかったこと
- 説明した：(1) 連続部分列の代入による分布学習器は、有界深さでも交差依存の組合せを全く汎化できず、入れ子は線形データで汎化する。(2) 06 の scheduling 層は依存の線形化（交差/入れ子）にほぼ不変で、block-degree そのもの。(3) 透明要素を持つ長距離制約のうち、順序に感応するもの（非対称異化・不透明母音・SP）と 3 類以上の OCP 異化は 02-v5 の骨格条件を満たさず、調和・2類異化は満たす。(4) 09 の指数 gap は語韻律の義務性・頂点性からは生じない。(5) 03 の三分法は自然な音韻制約では退化する。
- 仮定した：固定 operator、A/B 字母の可視性、固定深さ、tier 既知。
- 説明できなかった：人間が交差と入れ子を同程度に学ぶこと（処理・系列学習理論も説明する）、交差が処理上易しいこと（Bach et al.）。既存理論と異なる予測は出せなかった。

## 5. データ
人間データは取得していない。Öttl et al. (2015)、de Vries et al. (2012) の報告値を抽出ツールで読んだのみ。テスト項目の新規性は未確認。StressTyp2・UniMorph・UD は未取得（第一次選抜でこれらを使う候補が落ちたため）。

## 6. TCS #1 との比較
TCS #1（01_fixed-h-cfg、abstract を本文で確認）：固定有限半群 typing の下で代入可能 CFL を正例から多項式時間で再構成、特徴データの多項式上界（窓＋有限群の typing では通常の厚さで足りる）、二元半束 typing での指数下界（任意の set-driven operator に対する下界）。**一般性（クラス全体の定理）、深さ（上下界の対）、完全性**のいずれでも、今回の新規成果（固定族・固定学習器についての初等的定理）は TCS #1 に遠く及ばない。言語学的意義は両者とも未確立。

## 7. 統合構想
I（06+07）、II（02-v5+03+02-v3）とも不採用（11 参照）。

## 8. 次の単一の数学的急所 / 凍結理由
凍結理由：**既存定理の対象が有限人工族か、正則言語では結論が自明か、擬多様体レベルで退化する**ため、どの候補でも言語学的な識別予測に届かない。残る数学（深さ混合の交差言語の下界、消去射影＋計数条件）は言語学的必要性がなく、TCS 側の数学課題として記録するだけにする。

---

<!-- FILE: 15_NEXT_PROMPT_OR_FREEZE.md -->

# 15 — Freeze record (NO-GO): restart conditions only

判定 NO-GO のため次回依頼書は作らない。他の候補を勝手に続けない。

## 再開条件（いずれか一つが満たされたときのみ）
1. **A（交差/入れ子）**：固定深さ・A/B 字母 disjoint・訓練に現れない組合せだけのテスト項目を持つ、交差と入れ子の AGL 学習の**試行レベルの公開データ**が得られ、かつ、連続代入学習器以外の既存理論（系列学習、DLT、block-degree）が同じ予測をしないことを示す具体的な設計上の差が一次資料で特定できること。
2. **A（数学）**：深さを混ぜた交差言語について「どの有限 observer でも B_h は過剰汎化するか Ω(|L|) のデータを要する」が証明され、かつ、それが自然言語の動詞群の何らかの分布（コーパス上の深さ分布）と対応づけられる一次資料があること。
3. **C**：非正則な加法的計数条件と下正則の骨格が同時に働く**自然言語の現象**が一次資料で見つかること（現状見つからない）。
4. **B/D/E**：それぞれ、R_{m,q} の衝突構造を持つ実在のパラダイム、CR 型の構文モノイドを持つ自然な制約、二分木項としての自然な韻律表示、が一次資料で見つかること。

## TCS 側に記録だけする数学課題（Project #2 では扱わない）
- 02-v5 rem:projections の tier 版：L = E_T^{-1}(K) ∩ 計数条件 の τ（定理 C.T により LECom 外の骨格に帰着）。
- 07 の Discussion「自然な無限族」：深さ混合での代入可能性の崩壊（反例 A.5）を出発点にする。
- 定理 A.3 の最小性（1+r(k−1) が最小か）。

---

<!-- FILE: code/README.md -->

# code/ — Project #2 existing-theorems competition, Round 1

Python 3.13 (standard library only). All runs are deterministic (exhaustive enumeration, no randomness; conflict reporting sorted, verified under PYTHONHASHSEED = 1, 2). No external data are downloaded or redistributed.

| script | purpose | command | runtime (this machine) | output |
|---|---|---|---|---|
| `a_cfg_constructor.py` | library: the fixed-observer CFG constructor B_h (Rules R1–R5 of 06 l.227), crossed/nested languages (positional and shared alphabet), substitutability test | (imported) | — | — |
| `a_run_cfg.py` | HA2/HA3: star samples, minimum characteristic samples, CE-substitutability | `python3 a_run_cfg.py` | ~1 min | `a_run_cfg_results.json`, `logs/a_run_cfg.log` |
| `a_exhaustive_crossed.py` | Theorem A.2 check: L(B(K)) = K for all K (crossed), nested controls | `python3 a_exhaustive_crossed.py` | ~25 s | `a_exhaustive_crossed_output.txt` |
| `a_mixed_depth.py`, `a_mixed_depth_typed.py` | Counterexample A.5 (exploratory) | `python3 a_mixed_depth.py` etc. | ~20 s | `a_mixed_depth*_output.txt` |
| `a_scheduling.py` | Theorem A.1: nested vs crossed block-cover numbers; formula vs exhaustive search | `python3 a_scheduling.py 7 4` | ~2.5 min | `logs/a_scheduling.log` |
| `c_census.py` | HC1–HC3 census: two independent implementations (DFA transition semigroup vs predicate-only bounded Myhill congruence) | `python3 c_census.py 5 3` | ~1.8 min | `c_census_output.txt` |
| `c_tsl_families.py` | Corollary C.T′ families | `python3 c_tsl_families.py` | <1 s | `c_tsl_families_output.txt` |
| `e_prosody_check.py` | Proposition E.1 bounded check | `python3 e_prosody_check.py 9` | <1 s | `logs/e_prosody_check.log` |

Independent implementations: A.1 (closed formula vs exhaustive labeling search); C census (hand DFA + Moore minimization vs predicate-only congruence). Same-code reruns are reproducibility checks only, not independent verification.

Final rerun (2026-12-05): all scripts rerun; outputs identical to the first runs except the order of printed example conflicts in `a_mixed_depth.py` before the determinism fix (counts identical). `SHA256SUMS` lists the hashes of scripts, outputs and logs.

Finite scope: every computational statement is bounded as stated in 10_EXPERIMENT_RESULTS.md; none is a proof of an infinite statement. Proofs are in 04/06/07/08.
