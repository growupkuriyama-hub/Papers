# PROJECT2_LANGUAGE_TRADEOFF_ROUND1_FULL — The Mathematical Laws of Trade-offs in Human Language, Round 1（統合版）

2026-12-05 JST。各ファイルを省略なしで連結（出典ファイル名を見出しのコメントに示す）。コードは `code/` に別保存。


---

<!-- SOURCE FILE: 00_PROGRESS.md -->

# 00_PROGRESS — Project #2 独立探索 Round 1: The Mathematical Laws of Trade-offs in Human Language

開始: 2026-12-05 01:40 JST / Claude Opus 5.5

## 基点
- `git ls-remote`（開始時に実測）: origin/main = `04b687c40cabd6afaed7520426af65a8aa0ff37d`（過去の記録と同じだったが、実測で確認）。
- 新規ブランチ `project2/language-tradeoff-research`: リモートに存在しなかったため origin/main から作成。
- 参照のみ（変更しない）: `project2/possible-human-grammars-research` @ 97c2c3c48caedcff1199a08d4fd148efa7c96772（リモートに存在を確認）、`project2/poverty-of-stimulus-research` @ 37a91226…。
- 旧候補 C の資料: 上記ブランチの `round1-discovery/05_C_INFORMATION_TRADEOFF.md`, `10_CANDIDATE_COMPARISON.md`（ローカル clone から読み取り）。

## 権限
- このセッションで正規の手段により付与された push 権限を使用（同セッション内の前回作業で付与済み）。最初の push の成否を下に記録。

## 予定（依頼書 §7）
Phase 0 監査 → Phase 1 文献・現象固定・A–E 比較 → Phase 2 旗艦 ≤ 2 → Phase 3 敵対的検証 → Phase 4 事前固定の実証 → Phase 5 判定・保存

## commit / push 記録（全て push 成功、各回 `git ls-remote` で一致を確認; 新しい順）
- c8eadd6 significance/novelty, final decision (NO-GO 20/40/10), freeze conditions, code README
- c143ce4 prereg test results (inconclusive), flagship summary (none), adversarial review
- 509eaed PREREG (Part I of 12) fixed before extracting subject/object order data
- db3daaf formal model; routes A-E with theorems/reductions (A1 MSO no-gap, A2 SL failure, A3 log-vs-linear, B1 dichotomy, C matching, D online cue, E DOM price)
- f35fe49 baseline audit (old C recheck), primary literature, phenomena scope
- 47128e7 start record
- 以降: 再実行の確認・統合版（最終 SHA は最終報告に記載）

## 結論
- **NO-GO（凍結）**。採点 20 / 40 / 10（旧候補 C: 11 / 45 / 15）。
- 最重要の結果: Thm A1（MSO 定義可能な混同関係では、有限状態の局所標示が大域的最適の在庫数を達成する）と Thm A2・A3（それより強い局所性での初等的な分離）。
- 事前固定の実証（12）: 決着せず。予期しない観察は探索的。

## 未完
- 二方向（MSO 文字列変換）での Ω(d) 下界（予想）。
- Aissen 2003、Malchukov 2008、Berdicevskis & Piperski 2020 本文など未読資料（02, 13）。
- 12 の探索的観察の新データでの事前固定検定。

## 再現性（最終再実行 2026-12-05 JST, Python 3.13.18）
全 4 スクリプトを再実行。`code/out/*.json` 3 ファイルの SHA-256 が再実行前と完全一致（`code/out/SHA256SUMS.txt`）。stdout のみのスクリプト（t0, e1）は数値一致を目視確認。


---

<!-- SOURCE FILE: 01_BASELINE_AND_PAST_FAILURES.md -->

# 01 — ベースラインと過去の失敗

## 1. 旧候補 C の監査（`project2/possible-human-grammars-research` の `round1-discovery/05_C_INFORMATION_TRADEOFF.md`, `10_CANDIDATE_COMPARISON.md` を読み取り専用で確認）
- 旧モデル: 二項・二順序（確率 1−f, f）、各 NP が独立に確率 m で曖昧でない標識。誤り e(f,m) = (1−m)² min(f,1−f)、最小標示率 m* = max(0, 1 − sqrt(ε / min(f,1−f)))（min(f,1−f)=0 なら m*=0）。
- 再計算（`code/t0_oldC_recheck.py`）: 4 つの標識事象 × 2 順序の全列挙と閉形式が 441 格子点で一致。
- **何が自明だったか**: (i) 誤り事象を数えただけの閉形式、(ii) Fano 型の下界 h(f) − h(ε) との比較、(iii) 独立な階層を足すと連鎖律で和になる、(iv) 順列クラスの大きさ log|S| を数えるだけ。いずれも一般法則ではない。旧 C の採点 11 / 45 / 15（NO-GO）は今回の実績に数え直さない。

## 2. 今回のベースライン（これだけでは旗艦にしない）
- **完全復号**: H(M | O, A, C) = 0。A が運ぶ情報は I(M; A | O, C) = H(M | O, C)。
- **誤り ε**: 有限意味集合での Fano 下界。
- **零誤り・聞き手だけの側情報**: Witsenhausen (1976) — 送り手も Y を知るなら自明、知らないなら必要な信号アルファベットの大きさは特性（混同）グラフの彩色数。可変長は Alon–Orlitsky。[KNOWN]
- **語順を話し手が選べる場合（弱い保証 (b)）**: 各意味に一意な表層を割り当てる問題 = 二部グラフの飽和マッチング（Hall の定理）。[KNOWN] — 07 で確認。

## 3. 過去の失敗の共通点（方法上の教訓）
- 説明すべき構造を仮定（範疇・規則・処理器の定義）に入れてしまった（POS R1–5、語順普遍性 R1–2）。
- 有限の玩具で見た分離を一般法則と呼びかけた。
- 今回は: 符号器と復号器の情報・資源を対称に会計し、局所性の定義を先に固定し、既知の符号理論（彩色・マッチング・Fano）に還元できる部分を最初に切り離す。


---

<!-- SOURCE FILE: 02_PRIMARY_LITERATURE.md -->

# 02 — 一次文献監査（検索日 2026-12-05）

凡例: READ FULL / READ RELEVANT SECTIONS / ABSTRACT ONLY / UNAVAILABLE。読めた範囲だけを書く。逐語引用はしない。

| # | 文献 | 状況 | 観測・仮定・結論（読めた範囲） | 今回との重複・違い |
|---|---|---|---|---|
| 1 | Koplenig, Meyer, Wolfer & Müller-Spitzer 2017, PLoS ONE 12(3):e0173614, doi:10.1371/journal.pone.0173614 | ABSTRACT ONLY（+本文冒頭の抜粋） | 約 1,200 言語・1,500 超の聖書翻訳で、語順の情報量と語構造の情報量の間に負の統計的関係。Zipf の最小努力原理による解釈 | 相関研究。因果・機構の主張なし。今回の対象（符号器・復号器の制約）とは別 |
| 1b | CLREL 2025（ACL Anthology 2025.clrel-1.9）Koplenig 2017 の再検討 | ABSTRACT ONLY | 語境界の操作だけで同様のトレードオフが再現でき、形態と統語の交換の証拠とは見なせないと主張 | 相関の解釈への批判。**「総量一定」型の主張への警告** |
| 2 | Sinnemäki 2008, *Complexity trade-offs in core argument marking*, in Miestamo et al. (eds.), Language Complexity (SLCS 94) | ABSTRACT ONLY | 50 言語標本で、語順の機能的使用と形態標示（特に従属部標示）の有無に統計的に有意な逆依存 | 類型論的相関。Sinnemäki の他の研究ではトレードオフは多くが否定的という整理（2014 スライド） |
| 3 | Levshina 2021, Frontiers in Psychology 12:648200（trade-off から因果ネットワークへ） | ABSTRACT ONLY | 集計変数どうしの相関ではなく、用法の手がかりの因果ネットワークで見るべきと主張 | 方法論上の注意（集計変数の問題） |
| 4 | Berdicevskis & Piperski 2020, *Corpus evidence for word order freezing in Russian and German*, UDW 2020 pp. 26–33 | ABSTRACT ONLY | UD treebank で、格の共形などで項が形態的に区別できない節は S・V・O の順序がより固定的。両言語で有意 | **今回考えていた「共形 ⇒ 語順固定」の UD 検定は既知**。12 ではこれと異なる予測（一致の時点）を検定する |
| 5 | Bader & Meng 1999（J. Psycholinguistic Research 28）; Bornkessel, Schlesewsky & Friederici 2002; Bader, Häussler & Bayer（頻度と構造） | ABSTRACT ONLY | ドイツ語の主語・目的語曖昧性の処理、目的語先行の処理負荷、"den" の曖昧性の頻度 | 12 の検定設計の背景（一致による曖昧性解消のタイミング） |
| 6 | Witsenhausen 1976, *The zero-error side information problem and chromatic numbers*, IEEE Trans. IT 22(5):592–593 | ABSTRACT ONLY | 送り手も側情報を知るなら自明、知らないなら零誤りの最小アルファベットは特性グラフの彩色数 | **大域的な零誤り標示の基準そのもの** [KNOWN] |
| 7 | Alon & Orlitsky; Koulgi, Tuncel & Rose 2003（IEEE Trans. IT 49(1)）; Körner（グラフエントロピー） | ABSTRACT ONLY | 可変長・漸近の零誤り側情報符号化、complementary graph entropy | 漸近率の既知の枠組み |
| 8 | Gurevich & Shelah（無限二分木の MSO 一様化の否定）; Lifsches & Shelah 1996/1998（J. Symbolic Logic 61, 63）; Carayol & Löding 2007 | ABSTRACT ONLY | 無限二分木では MSO 定義可能な選択関数がない。定義可能な整列順序をもつ木では選択関数が定義可能 | 有限の順序木では文書順が MSO 定義可能なので一様化が成り立つ — 05 の Thm A1 で使う（自分で証明、既知の系と判断） |
| 9 | Nordlinger 1998, *Constructive Case* (CSLI); Sadler & Nordlinger 2006, Linguistics 44(3):459–487, doi:10.1515/ling.2006.016; Butt の書評 | ABSTRACT ONLY（+講義スライド） | 非配置型オーストラリア諸語で、格の豊富さと語順自由・不連続構成素を結びつける。格の積み重ね（Kayardild, Martuthunira）、節レベル情報の格標示（modal / complementizing case） | 05 の「積み重ね = 経路準同型標示」の言語学的対応物 |
| 10 | Aissen 2003（DOM）; Malchukov 2008（大域的な格分裂） | 本ラウンドでは未検索 → UNAVAILABLE | — | 09 で既知の機能的説明として扱い、新規性を主張しない |
| 11 | Futrell, Hahn, Gibson ら（効率的通信、依存距離） | 本ラウンドでは個別に未読（Round 1 の語順研究で一部要約のみ） | — | 依存距離は 12 の競合要因として言及のみ |
| 12 | Grambank / WALS / AUTOTYP | 未取得 | DOM・格の積み重ねの変数とライセンスは未確認 | 12 で必要データとして記録 |
| 13 | UD German-HDT（CC BY-SA 4.0）, UD German-GSD（CC BY-SA 4.0） | データ本体（前作業で取得済みの clone、HEAD 8c45e44 / f223fbc） | — | 12 の検定データ |

## 新規性の危険（最初に判明したもの）
- 大域的零誤り標示 = 彩色数（Witsenhausen）。
- 弱い保証（語順選択）= マッチング（Hall）。
- 共形 ⇒ 語順固定（Berdicevskis & Piperski 2020）。
- 格の豊富さ ⇔ 語順自由・不連続（Nordlinger）。
これらを新規成果として数えない。


---

<!-- SOURCE FILE: 03_LINGUISTIC_PHENOMENA.md -->

# 03 — 言語現象と測定単位の固定

## 比較した現象（依頼書 §6 の表から）
| 現象 | 今回の扱い | 理由 |
|---|---|---|
| 格標示と項の語順（同一節内） | 基準。大域的には Witsenhausen の彩色、言語内の相関は Berdicevskis & Piperski 2020 で既知 | 新規性の余地が小さい |
| 複数節の埋込み・再帰（節への所属） | **旗艦の数学的対象**（05） | 局所性と再帰が初めて本質的に効く唯一の場所 |
| DOM | 09（局所情報だけの標示と大域的標示の差） | 既知の機能的説明（Aissen, Malchukov）との差を確認する |
| 一致と格の冗長性・処理の時点 | **旗艦の検証対象**（08, 12）: 一致による曖昧性解消が遅れて来る場合に語順の固定が緩むか | オンライン復号とオフライン復号の予測が分かれる |

## 測定単位（混同しないために）
- **語順自由度**: (a) 文法上許される線形化集合 L(m)（強い保証）、(b) 話し手が選べる線形化（弱い保証）、(c) コーパスでの順序の分布。12 の実証で測るのは (c) の条件付き確率（OS 率）だけで、文法性は主張しない。
- **形態資源**: (i) 標識の種類数（在庫の大きさ）、(ii) 一語あたりの標識列の長さ、(iii) 標識を決める規則の局所性クラス。単位の違うものを足さない。
- **復元対象**: 各項のスロット（節への所属と役割）。情報構造・語用・韻律は対象外。語順が変われば情報構造が変わりうるので、12 では同義性を仮定せず、OS 率の条件間の差だけを見る。
- **文脈**: 観測可能な素性（有生性など）として定義し、正解を入れない（09）。

## 事前固定（Phase 2 の前）
- 旗艦の数学的対象: 再帰的な節構造での「節所属・役割の標示」に対する局所性クラス別の最小資源（05）。
- 旗艦の検証対象: ドイツ語の他動詞節で、格が共形のとき主語・目的語の数の不一致（＝定形動詞の一致）が曖昧性を解消する場合、その手がかりが**目的語・主語より前に来るか後に来るか**で OS 率が変わるか（08, 12）。


---

<!-- SOURCE FILE: 04_FORMAL_MODEL_AND_INFORMATION_BUDGET.md -->

# 04 — 形式モデルと情報予算（Phase 2 の前に固定）

## 1. 意味・表層・標示
- **意味** T: 有限の順序付き木。内部節点は述語（節）で、辺は有限アルファベット Γ のラベル（役割・補文関係）をもつ。葉の一部が**スロット**（項の位置）。各 n について有限集合 M_n（例: 深さ d の節連鎖、各節 K スロット）。
- **語彙の充填**: 各スロットに語彙集合 Λ（|Λ| ≥ 2）の語を独立に入れる。どの語もどのスロットに入れる（語彙で役割が漏れない）。動詞などの非スロット語は固定。
- **語順** O: 許容線形化の関係 L(T) を「スクランブリング領域」で与える。強い保証 (a) では、標識は意味だけで決まり（語順を見ない）、語順は L(T) から任意に選ばれる。
- **標示** A: 各スロットの語に付く標識列 μ(T, s) ∈ Σ*（|Σ| = q）。無標も一つの値として数える。
- **混同グラフ** G_T: スロット s ≠ t が辺で結ばれる ⟺ 許容線形化の下で、s と t の充填語を入れ替えた二つの意味が、標識を除いて同じ語列になりうる。
- **復号の要求**（強い保証 (a)、零誤り）: 混同する s, t には異なる標識（μ(T,s) ≠ μ(T,t)）。各スクランブリング領域で自由順序のとき、これは必要十分（領域内の任意の置換で、動いた語の標識が変わる）。

## 2. 局所性クラス（標識 μ を計算できる仕組み）
| クラス | 定義 | 言語学的対応 |
|---|---|---|
| GLOBAL | μ(T, s) は (T, s) の任意の関数 | 制約なし（Witsenhausen 型の基準） |
| MSO | 有限在庫で、各標識値の集合が MSO 論理式 φ_a(s) で定義可能（= 有限状態の二回走査の木の再ラベル付け） | 「木全体の有限状態的性質に依存してよい」形態 |
| SEQ | μ(T, s) = τ(path(s))。τ は経路語（根から s への辺ラベル列）上の決定的逐次変換器（状態 Q、遷移ごとの出力、終状態出力） | 継承・一致の拡散を有限状態で行う形態 |
| HOM | μ(T, s) = h(path(s))、h: Γ* → Σ* はモノイド準同型 | **格の積み重ね（Suffixaufnahme）**: 祖先との関係ごとに標識を一つずつ連結 |
| SL_w | μ(T, s) は経路の最後の w 辺のラベルと「根まで w 未満か」だけに依存 | 通常の格: 支配する述語と役割で決まる |
包含: SL_w, HOM ⊆ SEQ（SEQ は経路の任意の有限状態関数）; 有限在庫の SEQ ⊆ MSO ⊆ GLOBAL。

## 3. 資源
- 在庫の大きさ k = |{μ(T,s)}|（有限か無限か）、最大標識長 ℓ = max_{T,s} |μ(T,s)|。単位を混ぜない。

## 4. 情報予算（ベースライン）
- 一つの T について必要十分な在庫は χ(G_T)（彩色数）、可変長の最大長は ⌈log_q((q−1)χ + 1)⌉ − 1（空語を含む長さ ≤ ℓ の語は (q^{ℓ+1} − 1)/(q − 1) 個）。[KNOWN: Witsenhausen 1976 の単発版]
- 族 {G_T} 全体では k_GLOBAL = sup_T χ(G_T)。
- 弱い保証 (b)（話し手が語順を選べる）は 07 で扱う（マッチング問題）。


---

<!-- SOURCE FILE: 05_ROUTE_A_LOCAL_VS_GLOBAL.md -->

# 05 — ルート A: 局所的・構成的な符号化と大域的情報量の分離

## 0. 結論の要約
局所性クラスによって答えが三通りに分かれる。
1. **有限状態（MSO）の局所性では、在庫の大きさに分離はない**（Thm A1）。大域的な最適 sup χ が有限なら、有限状態の標示がちょうどそれを達成する。
2. **厳密に局所的な格（SL_w）**は、一様な再帰の上で節をまたぐ混同を一切解消できない（Thm A2）。
3. **混同が無制限に広がる**とき、大域的には長さ Θ(log d) で足りるが、逐次的な有限状態標示は Ω(d) を要し、格の積み重ね（HOM）は d + O(1) でそれを達成する（Thm A3）。

いずれの証明も初等的（一様化、経路の局所型、単項入力のポンピング）。**局所／大域の分離からは深い新法則は出ない**、というのがルート A の主結果（否定的）。

## 1. Theorem A1（有限状態局所性は在庫を増やさない）[PROVED; 既知の道具の系、UNVERIFIED NOVELTY]
**Statement.** Let the conflict relation be MSO-definable on ordered trees: there is an MSO formula φ(x,y) with G_T = {{s,t} : T ⊨ φ(s,t)} for all T in an MSO-definable class 𝒯. If k* := sup_{T∈𝒯} χ(G_T) < ∞, then there is an MSO-definable marking with exactly k* values that properly colours every G_T. If k* = ∞, no marking with a finite inventory exists in any class (GLOBAL included).
**Proof.** The relation "X₁,…,X_{k*} is a partition of the slots into independent sets of G_T" is MSO-definable: ψ(X̄) := partition(X̄) ∧ ∀x∀y (φ(x,y) → ⋀_a ¬(x∈X_a ∧ y∈X_a)). By hypothesis ψ is satisfiable in every T ∈ 𝒯. On finite ordered trees the document (pre-)order ≺ is MSO-definable, hence so is the lexicographic order on tuples of sets: X̄ <_lex Ȳ iff there is a node v and an index a such that (v ∈ X_a ↔ v ∉ Y_a), with v the ≺-least node at which some component differs, and (v,a) ordered lexicographically with v ∈ Y_a. The lexicographically least solution is defined by χ(X̄) := ψ(X̄) ∧ ∀Ȳ (ψ(Ȳ) → ¬ Ȳ <_lex X̄), which has exactly one solution in each T. Then φ_a(s) := ∃X̄ (χ(X̄) ∧ s ∈ X_a) defines the marking. Finite inventory needs ≥ χ(G_T) values for each T, so k* is optimal; if k* = ∞ no finite inventory suffices. ∎
- 言語学的意味: 標識が木全体の**有限状態**的性質に依存してよいなら、局所性は在庫の大きさを一つも増やさない。分離を生むのは、もっと強い局所性（自然言語の格は通常それ）だけ。
- 既知性: 有限の順序構造での MSO 一様化は、定義可能な整列順序からの標準的な系（Lifsches & Shelah の「定義可能な整列順序をもつ木は選択関数をもつ」と同じ原理）。MSO 定義可能な再ラベル付けが有限状態（二回走査）で計算できることも既知とみなす（書誌は本ラウンドで未照合）。

## 2. Theorem A2（厳密に局所的な格は節をまたぐ混同を解消できない）[PROVED; 初等的]
**Statement.** Consider chains of d clauses (all clause edges labelled c), K slots per clause, and scrambling window s ≥ 1 (slots in clauses i, j conflict iff |i − j| ≤ s). For every fixed w, no SL_w marking (with any inventory) is proper for all d; precisely, SL_w is proper on the d-chain iff d ≤ w + 1. For s = 0 (clause-bounded scrambling) SL_0 with K marks (role only) is proper for all d.
**Proof.** The SL_w type of slot (i, r) is (min(i, w), r). If d ≥ w + 2, the slots (w, r) and (w+1, r) have the same type and conflict (|w − (w+1)| = 1 ≤ s). If d ≤ w + 1, all types (i, r) are distinct. For s = 0 conflicts are inside a clause, where roles differ. ∎ 計算でも d ≤ 6 で確認（`code/a1_local_vs_global.py`）。
- 一方、**SEQ の mod-(s+1) 計数** μ(i, r) = (i mod (s+1), r) は χ = K(s+1) 個の標識で全ての d に対して正しい（A1 の具体化）。厳密局所と有限状態の間には「有限 vs 不可能」の分離があるが、その理由は単に「局所型が深さを見分けられない」ことである。
- 言語学的意味（モデル内）: 格が支配述語と役割だけで決まるなら、同じ型の節が繰り返す構造では、**節をまたぐスクランブリングは格だけでは決して曖昧性を解消されない**。強い保証 (a) の下では、スクランブリングを節内に限る（語順の局所性）か、別の手がかりが要る。

## 3. Theorem A3（無制限の混同: 対数 vs 線形）[PROVED; 単項ポンピング]
**Statement.** Chains of d clauses, unbounded scrambling (all Kd slots pairwise conflict), output alphabet size q ≥ 2.
(i) GLOBAL: minimal maximum mark length = ⌈log_q((q−1)Kd + 1)⌉ − 1 = Θ(log d).
(ii) SEQ with state set Q: every proper marking has maximum length ≥ (d − 1 − 2|Q|)/|Q|, for every K ≥ 1.
(iii) HOM (case stacking, h(c) of length 1): maximum length d − 1 + ⌈log_q K⌉ + O(1) suffices.
Hence stacking is optimal among sequential markings up to the factor |Q|, and every sequential marking is exponentially longer than the global optimum.
**Proof.** (i) counting of words of length ≤ ℓ. (ii) Fix a role r and consider the path words c^i r, i = 0, …, d−1, which must receive pairwise distinct marks. Reading c^i, the deterministic transducer's state sequence is eventually periodic with preperiod a ≤ |Q| and period p ≤ |Q|; let y be the output emitted along one period. If y = ε, the mark of c^i r for i ≥ a depends only on (i − a) mod p, so at most a + p ≤ 2|Q| distinct marks occur — impossible when d > 2|Q|. If |y| ≥ 1, the output after c^i has length ≥ ⌊(i − a)/p⌋ ≥ (i − 2|Q|)/|Q|; take i = d − 1. (iii) μ(i, r) = c'^i · code(r) with a fixed code of the K roles of length ⌈log_q K⌉. ∎
- 計算（|Q| ≤ 2、出力 {0,1}、全変換器の総当たり、d ≤ 10）: 最小の最大長 = 0,1,1,2,2,3,3,4,4,5（≈ ⌈(d−1)/2⌉）、大域最適 = ⌈log₂(d+1)⌉ − 1 = 0,1,1,2,2,2,2,3,3,3、積み重ね = d − 1。下界 (ii) と矛盾しない。
- [CONJECTURE] 二方向（MSO 文字列変換）でも Ω(d) — 未証明。

## 4. 自明性・循環性・非対称性の試験（§5 の 1–3, 5）
- 自明性: A1 の基準値は彩色数そのもの（Witsenhausen）。A2 は局所型の数え上げ、A3 は単項ポンピング。**どれも既知の道具の直接の帰結**。
- 循環性: 局所性クラスは言語学から独立に定めた（SL = 支配述語と役割、HOM = 積み重ね）。ただし「同型の節が繰り返す」一様な連鎖という最悪ケースを選んでいる。自然言語の節は動詞が異なり、動詞の語彙が手がかりになる（語彙漏洩を許せば分離は消える）。
- 非対称性: 語順側は「スクランブリング窓 s」で、形態側は「局所性クラス」で制約した。両側とも意味だけから決まり、語順は標識を見ない。会計は対称。
- 深さ: A2・A3 は全ての d について証明。

## 5. ルート A の判定
**[FAILED ROUTE as flagship]**: 局所／大域の分離は (i) 有限状態局所性では存在せず、(ii) 厳密局所性では「局所型が深さを見分けない」という自明な理由で生じ、(iii) 無制限の混同では単項ポンピングで決まる。いずれも Shannon/彩色/有限オートマトンの既知の言い換えで、依頼書が禁じる「深さによる作為的な分離」に近い。
**ただし一つだけ残る言語学的な観察**: 自然言語が実際に使う節所属の標示は積み重ね（HOM）や complementizing case であり、有限状態として最も安い mod 計数（深さの偶奇で標識を変える）は報告がない（文献未調査 — 未確認）。もしこれが一般的に正しければ、「形態の局所性クラスは有限状態ではなく準同型的である」ことを示唆する。ただしこれは観察であって、今回の定理から導かれる予測ではない。


---

<!-- SOURCE FILE: 06_ROUTE_B_ALGEBRA_AND_CONFLICT_GRAPHS.md -->

# 06 — ルート B: 曖昧性グラフ・有限モノイド・正則性

## 1. 問い（B★）
彩色数が有限であることと、有限状態（有限モノイド）の素性で全深さの曖昧性を解消できることの間のギャップを特徴付けよ。

## 2. 結果
**Theorem B1（ギャップの二分法）[PROVED]**
(i) 混同関係が MSO 定義可能なら、ギャップはない: sup χ < ∞ ⇒ 有限状態（MSO 再ラベル付け）で sup χ 色の正しい標示が存在する（Thm A1）。
(ii) 混同関係が正則でなければ、ギャップは生じうる: 節連鎖で「深さ i と 2i のスロットが混同する」族では、各 G_T は道の和（森）なので χ ≤ 2 だが、**いかなる有限在庫の SEQ 標示も正しくない**。
*Proof of (ii).* 一様な連鎖上の SEQ 標示は深さ i の単項入力 c^i の有限状態関数なので、ある a, p について i ≥ a では i mod p だけに依存する。i を a 以上の p の倍数にとれば i と 2i は同じ剰余（0）で同じ標識をもつが、両者は混同する。∎
- 言語学的評価: (ii) の「深さの倍」のような非正則な混同関係は自然言語の語順の自由度として動機づけられない（スクランブリングは窓・節境界のような局所的・正則な関係で記述される）。したがって**自然な混同関係ではギャップは (i) により消え、ギャップが出るのは不自然な (ii) だけ**。依頼書の分類で「純数学の別問題」に属する。

## 3. 有限モノイドによる表現
- SEQ 標示の在庫が有限なら、標識は経路語の有限モノイド M への準同型像（とその状態）で決まる（構文モノイド）。Thm A1 の標示は二回走査の木オートマトンで計算でき、その遷移モノイドが有限モノイドを与える。
- 単項の経路語（一様な連鎖）では、有限モノイドの像は周期 p の循環群部分と前周期で決まる。B1 (ii) と A2 はこの事実の直接の帰結。**著者の有限半群型付けの道具は、ここではこの初等的事実以上のものを生まない**（接続は試みたが、新しい量は出なかった）。

## 4. 関連する既知問題との関係
- 零誤り側情報の彩色（Witsenhausen）、MSO 一様化（有限の順序木では成立、無限二分木では不成立: Gurevich–Shelah）、有限状態一様化。B1 (i) は有限木での一様化の直接の応用。
- RS の衝突グラフ（分布的代入の安全性）とここでの混同グラフ（意味復号）は別物で、同一視しない。RS∩CFL の未解決問題（衝突グラフの有限クリーク数の十分性）には還元しなかった（今回の問いには不要）。

## 5. 判定
[FAILED ROUTE as flagship]: B★ の答えは「自然な（正則な）混同関係ではギャップなし、ギャップは非正則な混同関係でのみ」で、両方とも初等的。


---

<!-- SOURCE FILE: 07_ROUTE_C_RECURSIVE_TRADEOFFS.md -->

# 07 — ルート C: 再帰的な意味合成・語順選択・標示の達成可能領域

## 1. 弱い保証 (b)（話し手が語順を選べる）[KNOWN の適用]
意味の集合 M、各意味 m の許容表層集合 S(m)（無標の語列）、標識の在庫 k とする。各意味に互いに異なる（標識付き）表層を割り当てられる ⟺ 二部グラフ M — (表層 × 標識列) が M を飽和するマッチングをもつ（Hall の条件: 任意の部分集合 X ⊆ M について |∪_{m∈X} S_k(m)| ≥ |X|）。最小の k はこの条件を満たす最小値。
- 強い保証 (a) との差: (a) は混同グラフの彩色（全ての許容語順で復号）、(b) はマッチング（どれか一つの語順で復号）。語順選択が符号になるので (b) は一般にずっと安い。例: 二項・二順序・語彙共通で、(a) は 2 標識が必要、(b) は 0 標識（語順を役割の符号に使う）。
- この差は「語順が自由」の二つの意味（文法的に許容される全順序 vs 話し手が選ぶ順序）の差そのものであり、言語学の用語の区別（03）に対応するが、数学的には既知（彩色 vs マッチング）。

## 2. 加法性 [PROVED; 初等的] と、その破れ [KNOWN]
- 互いに混同しない独立な領域（節ごとのスクランブリング、s = 0）では G_T は領域ごとのグラフの非交和なので χ(G_T) = max の領域、標識を領域ごとに独立に付ければよい（在庫は加法的でなく max）。長さで測れば各領域で ⌈log_q χ_i⌉。
- 複数の文（あるいは複数の独立な領域の同時符号化）では、零誤り符号化で**ブロック符号化が節約を生みうる**ことが Witsenhausen 以来知られている（積グラフの彩色数は乗法的でない）。自然言語の形態は項ごと（語ごと）に標識を付けるので、この節約を使わない。「語ごとの標示の価格」= 積グラフの彩色数の乗法性からのずれ — これは既知の零誤り情報理論の量で、新しい言語学的法則ではない。

## 3. C★ の判定
[FAILED ROUTE]: Pareto フロンティアは (a) では彩色、(b) ではマッチングで完全に与えられ、再帰が入っても独立な領域では max/加法で分解する。再帰に固有の非加法性は、05 の局所性クラスを入れたときにだけ現れ、それは 05 の初等的な分離に帰着する。順列クラス（Sep, Av(213)）への接続は、項の同定に効かない（範疇が区別されれば追加情報不要）ので試みない（旧 C の失敗の繰り返しになる）。


---

<!-- SOURCE FILE: 08_ROUTE_D_PROCESSING_AND_NOISE.md -->

# 08 — ルート D: 処理制約とノイズ頑健性

## 1. 消失ノイズと冗長性 [KNOWN]
二つの手がかり（格 A と一致 V）が独立に確率 e_A, e_V で消失するなら、両方が混同を解消する場合の誤り（推測を除く）は e_A e_V。冗長性は消失耐性を与える — 反復符号の初歩。ノイズ源の独立性は文献で検証していないので、これを言語学的予測には使わない。

## 2. オンライン復号と手がかりの時点 [PROVED; 初等的]
**Definition.** 遅延 δ の復号器は、各スロットの語を読んでから δ 語以内に、そのスロットを確定しなければならない（記憶は任意）。オフライン復号器は文末まで待てる。
**Proposition D1.** 強い保証 (a) の下で、混同する s, t を区別する手がかりが、s の位置から δ 語より後にしか現れない許容線形化があるなら、遅延 δ の復号器では零誤り復号は不可能。逆に、全ての許容線形化で各混同が δ 語以内の手がかりで解消されるなら可能。
*Proof.* 遅延 δ の時点で二つの意味の観測が一致するので、確定した答えはどちらかで誤る。逆は、手がかりが来た時点で一意に決まることから。∎
- これ自体は自明。意味があるのは**言語学的な帰結が二つのモデルで分かれる**こと:
  - オフライン（大域的情報）モデル: 曖昧性が文のどこかで解消されれば十分。ドイツ語で格が共形でも、主語と目的語の数が違えば定形動詞の一致が解消するので、語順の固定（freezing）は不要。
  - オンライン（遅延の小さい）モデル: 一致が後に来る節（動詞末尾）では役に立たず、語順の固定が残る。一致が先に来る節（V2 で定形動詞が二項より前、または間）では解消される。
- この差は 12 で事前固定して検定する（**今回のラウンドで唯一、モデル間で予測が分かれる実証可能な点**）。

## 3. 判定
D★（同じ情報量で処理可能性が違う必要十分条件）は Prop. D1 で与えられるが自明。新しさは数学ではなく、オンライン／オフラインの区別を言語内のコーパスで識別する検定設計にある（12）。


---

<!-- SOURCE FILE: 09_ROUTE_E_CONTEXT_AND_DOM.md -->

# 09 — ルート E: 談話・意味的制約を含む条件付き相補性、DOM

## 1. モデル
文脈 C = 両項の有生性（話し手・聞き手とも観測）。役割が混同するのは両項が有生のとき（可逆的事象）だけ、という理想化（有生性を無償のオラクルにしないため、ここでは「両方有生なら役割は文脈から推定できない」ことだけを使う）。

## 2. 結果 [PROVED; 初等的] / [KNOWN の言い換え]
- 大域的方策（両項を見て標示を決める）: 目的語に標識を付けるのは両方有生のときだけで、標示率 = P(両方有生)。
- 目的語局所の方策（標識は目的語自身の素性だけで決まる）: 零誤りには、有生の目的語に常に標識が要る。標示率 = P(目的語有生)。
- **局所性の価格** = P(主語無生 ∧ 目的語有生)。例示（独立仮定、コーパス推定ではない; `code/e1_dom_price.py`）: P(S 有生)=0.9, P(O 有生)=0.3 なら大域 0.27、局所 0.30、価格 0.03。
- 解釈: 有生の目的語に標識を付ける Aissen 型の DOM は、目的語局所の零誤り最適方策と一致し、局所性の価格は小さい（無生の主語と有生の目的語の組が稀なら）。これは**既存の機能的説明（Aissen 2003; 効率的通信による説明）の言い換え**で、新しい予測はない。主語の素性も見る「大域的な格分裂」が稀なことは、価格が小さいことと整合するが、頻度の説明にはコストのモデル化が別に要る。

## 3. 「総複雑性一定」への反例
同じ H(M | O, C) をもつ二体系で、局所標示の最適値が違う例は §2 の通り自明に作れる（大域方策と局所方策の差）。したがって「語順 + 形態の情報量の和が一定」という主張は、**局所性クラスを固定しない限り意味をもたない**。これは新しい定理ではなく、測定量を定義しない保存則への注意。

## 4. 判定
[FAILED ROUTE as flagship]: E★ は既知の零誤り符号化と DOM の機能的説明に完全に吸収される。


---

<!-- SOURCE FILE: 10_FLAGSHIP_THEOREMS.md -->

# 10 — 旗艦定理（候補の絞り込みの結果）

## 結論: 旗艦となる定理は見つからなかった
Phase 2 で「最大二つ」に絞る対象として、(1) ルート A/B の局所性分離（05, 06）、(2) ルート D のオンライン／オフライン（08, 12）を選んだ。

| 候補 | 得たもの | 旗艦にならない理由 |
|---|---|---|
| A/B: 局所性クラスと最小標示資源 | Thm A1（MSO 局所性は在庫を増やさない）、Thm A2（厳密局所の格は一様再帰で節間混同を解消不能）、Thm A3（無制限混同で log vs 線形、積み重ねが逐次クラスで定数倍最適）、Thm B1（正則な混同ではギャップなし、非正則でのみギャップ） | 全て初等的（一様化・局所型・単項ポンピング）で、既知の零誤り符号化・有限オートマトンの道具の直接の帰結。分離は「深さ」による作為的なものに近い |
| D: 手がかりの時点 | Prop. D1（自明）と、それに基づく事前固定のコーパス検定 | 検定は決着せず（12）。数学的内容はない |

## 証明済み定理の依存関係
| 定理 | 依存 | 状態 |
|---|---|---|
| A1 | 有限順序木での MSO 一様化（文書順の定義可能性）、Witsenhausen の基準 | [PROVED], 新規性は未確認（既知の系と判断） |
| A2 | なし | [PROVED], 初等的 |
| A3 | 決定的逐次変換器の単項入力での周期性 | [PROVED], 初等的 |
| B1 (i) | A1 | [PROVED] |
| B1 (ii) | 単項の有限状態関数の周期性 | [PROVED], 非自然な混同関係 |
| C（弱い保証 = マッチング） | Hall | [KNOWN] |
| D1 | なし | [PROVED], 自明 |
| E（DOM の局所性の価格） | 計数 | [PROVED], 既知の機能的説明の言い換え |


---

<!-- SOURCE FILE: 11_COUNTEREXAMPLES_AND_ADVERSARIAL_REVIEW.md -->

# 11 — 反例と敵対的検証（§5 の 9 試験）

| 試験 | 結果 |
|---|---|
| 1 自明性 | 大域的最適は彩色（Witsenhausen）、弱い保証はマッチング（Hall）、消失ノイズは反復符号。A1–A3, B1 は既知の道具（一様化・ポンピング）の直接の帰結。**どのルートも自明性試験を通過しなかった** |
| 2 循環性 | 局所性クラスは言語学から独立に定めた（SL = 支配述語と役割、HOM = 積み重ね）。ただし「同型の節が繰り返す」最悪ケースを選んでおり、自然言語の動詞の語彙差を手がかりとして禁じている（語彙漏洩を許すと A2, A3 の分離は消える） |
| 3 非対称性 | 語順側（窓 s）と形態側（局所性クラス）の両方を意味だけから決め、語順は標識を見ない。会計は対称 |
| 4 深さ | A2, A3, B1 は全 d で証明。有限状態数は固定（|Q| を d とともに増やしていない） |
| 5 語彙・意味漏洩 | スロット充填は共通語彙。動詞の差は漏洩として除外した。12 の検定では正解の格ラベルを使わず、名詞の性・数から共形を判定 |
| 6 競合説明 | A2 の帰結（節間スクランブリングは格だけでは解消できない）は「節を隔てた項は語順か語彙で識別される」という単純な説明と同じ予測。E は Aissen 型の機能的説明と同じ |
| 7 零誤り vs 確率 | 全ての定理は零誤り・最悪時。実際の言語は曖昧性を許容するので、(c) 平均誤りの下では A2 の不可能性は「稀な曖昧性」に弱まる |
| 8 表現不変性 | 標識を独立語にしても（後置詞）結論は同じ（標識列としての長さが変わるだけ）。ラベルの付け替えに不変 |
| 9 最小反例 | B1 (ii): 深さ i と 2i の混同 — χ ≤ 2 だが有限状態標示は存在しない（最小の不自然な反例）。A2: d = w + 2 で SL_w が失敗する最小例 |

## 三視点
- 数学者: 正しいが浅い。新しい数学的対象は生まれていない。
- 統語論・類型論: A2 の帰結は既知の直観（節をまたぐ項の同定は語順・語彙・意味に頼る）の形式化にすぎない。「mod 計数の格が存在しない」という観察は文献で未確認。
- 心理言語学: 12 の検定は決着せず、予期しない観察（動詞末尾節での freezing の不在、一致の半分の効果）は交絡を統制していない。


---

<!-- SOURCE FILE: 12_PREREG_AND_EMPIRICAL_TESTS.md -->

# 12 — 事前固定の仕様と実証（Part I: 仕様、データ集計の前に commit）

**本研究内部の事前固定であり、外部の事前登録ではない。** Part I を commit した後にのみ集計する。UD German-HDT は以前の別作業（動詞群の抽出）で取得済みだが、主語・目的語の語順はまだ集計していない。

## 1. 問い（08 のルート D から）
格が主格・対格で共形のとき、主語と目的語の数の不一致（＝定形動詞の一致）が曖昧性を解消する。その手がかりが**両項の後に来る**場合と**二項目より前に来る**場合で、目的語先行（OS）の使用が変わるか。
- 既知の基準（Berdicevskis & Piperski 2020）: 形態的に曖昧な節は語順が固定的（freezing）。**これの再現は新規ではない**。
- 新しい点: 一致による解消が「オフラインで十分」か「オンラインで手がかりの時点が問題」かを、言語内で識別する。

## 2. データ
- 主: UD_German-HDT @ 8c45e44（CC BY-SA 4.0）、全 split。再現: UD_German-GSD @ f223fbc（CC BY-SA 4.0）。
- コーパス本体は commit しない。集計値とコードのみ。

## 3. 単位と抽出規則（固定）
- 節 = UPOS VERB のトークン h で、deprel nsubj の依存要素 S がちょうど一つ、obj の依存要素 O がちょうど一つ、S と O がともに UPOS NOUN。h に iobj, expl, csubj, ccomp の依存要素があれば除外。
- 定形動詞 fv: h が VerbForm=Fin なら h、そうでなければ h の aux / aux:pass 依存要素で VerbForm=Fin のもの（ちょうど一つ）。なければ除外。
- **NP の主格・対格の曖昧性**（名詞の素性から決める; 正解の格ラベルは使わない）: 明確 ⟺ Gender=Masc かつ Number=Sing かつ det または amod の依存要素をもつ。それ以外は曖昧（女性・中性・複数、または限定詞も形容詞もない男性単数）。Gender/Number が欠けていれば除外。
- 条件: **C** = S, O の少なくとも一方が明確。**A** = 両方曖昧かつ Number(S) ≠ Number(O)（一致が解消）。**B** = 両方曖昧かつ Number(S) = Number(O)（完全に曖昧）。
- 時点: **late** = pos(fv) > max(pos(S), pos(O))（一致は両項の後）; **early** = pos(fv) < max(pos(S), pos(O))（二項目より前に一致が得られる）。
- OS ⟺ pos(O) < pos(S)。

## 4. 予測と判定規則（固定）
各時点 t ∈ {late, early} で P_t(OS | A), P_t(OS | B), P_t(OS | C) を計算し、
R_t = (P_t(OS|A) − P_t(OS|B)) / (P_t(OS|C) − P_t(OS|B))。
- **H_off（オフライン・大域的情報）**: R_late ≈ R_early ≈ 1。
- **H_on（オンライン・手がかりの時点）**: R_late ≈ 0, R_early ≈ 1。
- 判定: 節単位のブートストラップ（2000 回、seed 20261205）で 90% 区間。(i) R_early − R_late の区間が 0 を含まず正 → H_on を支持。(ii) R_late の区間が 1 を含み 0 を含まない → H_off を支持。(iii) それ以外 → 決着せず。A または B の分母が時点のどちらかで 100 未満なら → 判定不能。
- 副次（既知の再現）: P(OS | B) < P(OS | C)。

## 5. 交絡と限界（事前に記載）
- 数の不一致は定性・既知性・有生性と相関しうる。有生性・定性・情報構造は統制しない（UD に十分な素性がない）。
- 書き言葉（新聞・技術記事）。話し言葉の産出には一般化しない。
- 文法性は主張しない（コーパス頻度のみ）。
- この検定は 05–09 の定理を検証するものではない（それらは否定的・初等的）。検定するのは、オンライン／オフラインの区別という 08 のモデル間の差だけ。

---

# Part II — 結果（Part I を commit 509eaed5 した後に実行; `code/p1_german_agreement_timing.py`）

## HDT（主データ, 8c45e44）: 35,694 節
| 時点 | 条件 | OS / N | P(OS) |
|---|---|---:|---:|
| late（一致は両項の後） | A（共形・数が不一致 → 一致が解消） | 56 / 1,337 | 4.19% |
| late | B（共形・数が一致 → 完全に曖昧） | 62 / 1,536 | 4.04% |
| late | C（少なくとも一方が明確な格） | 45 / 1,617 | 2.78% |
| early（二項目より前に一致） | A | 707 / 8,966 | 7.89% |
| early | B | 672 / 9,894 | 6.79% |
| early | C | 1,104 / 12,344 | 8.94% |

- R_late = −0.12（90% 区間 −2.82〜0.97）。分母 P(C) − P(B) が負で、比は不安定。
- R_early = 0.51（90% 区間 0.23〜0.78）。
- R_early − R_late: 90% 区間 −0.49〜3.27（0 を含む）。
- **事前固定の判定: 決着せず（inconclusive）**。H_on も H_off も支持されない。

## GSD（再現, f223fbc）: 1,420 節
late の A, B の分母が 100 未満（44, 56）→ **判定不能**（事前固定どおり）。

## 予期しなかった観察（探索的、検証ではない）
1. **動詞末尾の節（late）では freezing が再現されない**: 格が明確な節の OS 率（2.78%）が、完全に曖昧な節（4.04%）より**低い**。Berdicevskis & Piperski 2020 の全体的な効果は、この抽出では V2 型の節（early: 8.94% > 6.79%）でだけ見られる。動詞末尾の節で名詞二つの OS が何によって決まっているか（関係節・情報構造・定性など）は統制しておらず、解釈しない。
2. **early の節で、一致による解消は格による解消の約半分の効果**（R_early ≈ 0.5、区間は 0 も 1 も含まない）。純粋なオフライン（R ≈ 1）とも、早い一致を完全に使うオンライン（R ≈ 1）とも合わない。交絡（数の不一致と定性・既知性の相関）で説明できる可能性を排除していない。
3. これらは新しい予測の検証ではない。新しいホールドアウト（別コーパス、例えば TIGER や話し言葉コーパス、ライセンス確認要）で事前固定し直さない限り「未検証」。


---

<!-- SOURCE FILE: 13_LINGUISTIC_SIGNIFICANCE_AND_NOVELTY.md -->

# 13 — 言語学的意義と新規性（専門外の研究者向け）

## 従来説明できなかったことを、今回の結果は説明するか
**しない。** 今回の定理は、「格と語順の交換」について次のことを明確にしただけである。
1. 標識の付け方を木全体の有限状態的性質に依存させてよいなら、局所性は必要な格の種類数を一つも増やさない（Thm A1）。したがって「局所的な形態だから格がたくさん要る」という説明は、局所性を**有限状態より強く**（支配述語と役割だけ、など）定めない限り成り立たない。
2. 格が支配述語と役割だけで決まる（通常の格）なら、同じ型の節が入れ子になる構造では、**節をまたいで動く項を格だけで同定することは原理的にできない**（Thm A2）。節をまたぐ語順の自由は、語順の局所性・語彙・意味・別の標示（積み重ね・complementizing case）に頼るほかない。これは類型論者の直観（Nordlinger の constructive case など）の形式化で、新しい予測ではない。
3. 項が無制限に節をまたいで動けるなら、逐次的な形態では標識の長さが埋め込みの深さに比例して伸びるほかなく、格の積み重ねはその最適解（定数倍以内）である（Thm A3）。ただし自然言語に無制限の深さの節間スクランブリングはない。

## 既存の説明に対して何が加わるか
- 「格が多ければ語順が自由」: 今回の結果は、**どの意味での「語順の自由」か**（全ての許容順序で復号 = 彩色、話し手が選ぶ順序で復号 = マッチング）と、**どの局所性の格か**を区別しないと、この命題は真偽が定まらないことを示す。
- 効率的通信・情報理論: 大域的には Witsenhausen の彩色そのもの。局所性クラスを入れても、有限状態なら差はなく、強い局所性では差は自明な理由で生じる。
- DOM: Aissen 型（目的語の素性だけで標示）は目的語局所の零誤り最適方策と一致する。既知の機能的説明の言い換え。

## 不可能・不利となる体系（モデル内）
- 厳密局所の格だけを持ち、同じ型の節の間で自由なスクランブリングを許し、他の手がかりがない体系は、零誤りでは不可能。
- 有限状態としては最も安い「埋め込みの深さの偶奇で格を変える」体系は可能だが、報告されているかは未確認（今回の文献調査では見つけていない）。

## 橋渡しの仮定と、その独立の根拠
- 零誤り・最悪時の保証は自然言語には強すぎる（曖昧性は許容される）。独立の根拠はない。
- 「同型の節の繰り返し」は語彙差を無視した最悪ケース。

## 研究者が予想しなかった観測の予測
- 予測として固定したのはオンライン／オフラインの区別（12）だけで、結果は決着しなかった。予期しない観察（動詞末尾節での freezing の不在）は探索的で、新しいデータでの事前固定が要る。

## 新規性の判定
| 結果 | 正しさ | 新規性 |
|---|---|---|
| A1 | 証明 | 既知の道具の系（未確認だが新規とは主張しない） |
| A2, A3, B1, D1, E | 証明 | 初等的。言語学的な形での明示は文献で未確認 |
| C | 既知 | なし |
| 12 の検定設計（一致の時点による識別） | — | 文献未確認（心理言語学の処理実験では一致による曖昧性解消は既知の操作） |
未読: Aissen 2003, Malchukov 2008, Futrell/Hahn らの個別論文、Koplenig 2017 の本文、Sinnemäki 2008 の本文、Berdicevskis & Piperski 2020 の本文（抽出規則の比較ができていない）。


---

<!-- SOURCE FILE: 14_FINAL_DECISION.md -->

# 14 — 最終判定

## 判定: **NO-GO（凍結）**
理由（依頼書 §8 の NO-GO 条件に該当するもの）:
- 得られた数学的結果は、Shannon/Fano・零誤り彩色（Witsenhausen）・マッチング（Hall）・有限状態の周期性・MSO 一様化の**既知の道具の直接の帰結**で、それらに吸収されない一般定理は見つからなかった。
- 局所／大域の分離は、有限状態局所性では**存在しない**（Thm A1）か、深さだけで決まる初等的な理由で生じる（Thm A2, A3）。後者は依頼書が禁じる「深さによる作為的な分離」に近い。
- 競合理論（単純な語順局所性・語彙・機能的 DOM 説明）に対する予測差がない。唯一の予測差（12）は事前固定した検定で決着しなかった。

## 採点（100 点満点、主観的尺度。確率ではない）
| 項目 | 配点 | (i) 証明・検証済み | (ii) 次の旗艦と検証が成功した場合 |
|---|---:|---:|---:|
| 言語学の根本問題 | 30 | 5 | 12 |
| 現象の説明力 | 25 | 3 | 10 |
| 数学の強さ・一般性 | 20 | 5 | 8 |
| 先行研究との差 | 15 | 2 | 5 |
| 実現可能性 | 10 | 5 | 5 |
| **合計** | | **20** | **40** |
| (iii) 継続妥当性 | | **10** | |
- 旧候補 C（11 / 45 / 15）との比較: (i) は +9（一般の d・一般の局所性クラスで証明した否定的定理群と、事前固定の検定を実施）、(ii) は −5（局所性という最も有望に見えた入口が A1 で閉じた）、(iii) は −5。
- (ii) の前提: 「強い局所性クラス（SL と HOM の間）での最小資源が、既知の道具に還元できない形で特徴付けられ、それが類型論データ（格の積み重ね・節間スクランブリングの分布）で検証される」— 具体的な命題を立てられていないので、条件付き点は低い。

## TCS #1 との比較
- 数学: TCS #1 の一般定理（固定有限半群型付けの下での分布学習、多項式時間再構成、特徴データ量）に比べ、今回の定理は全て初等的。比較にならない。
- 言語学: 今回の結果は格と語順のトレードオフの議論で「何を固定しないと命題が意味をもたないか」を明確にした点に意義があるが、新しい説明・予測はない。
- **TCS #1 と同等以上の価値への道筋は示せない。**

## 最重要の結果（一文）
有限の順序木上で MSO 定義可能な混同関係について、彩色数が有限なら、木全体の有限状態的性質に依存する局所的な標示がちょうど大域的最適の在庫数を達成する（Thm A1, 証明済み）。したがって局所／大域の分離は有限状態より強い局所性でしか生じず、そこでは深さに関する初等的な理由で決まる（Thm A2, A3, 証明済み）。


---

<!-- SOURCE FILE: 15_NEXT_PROMPT.md -->

# 15 — 凍結理由と再開条件（NO-GO のため次ラウンド依頼書は作らない）

## 凍結理由
14 の通り。局所性・再帰・文脈のどの入口でも、結果は既知の零誤り符号化・有限状態の周期性・マッチングに還元された。

## 再開条件（いずれかを満たすときだけ再検討）
1. **局所性クラスの言語学的確定**: 自然言語の格・一致の局所性が SL と HOM の間のどのクラスに入るか（例: 「支配述語・役割・一段上の節の型」まで）を、類型論の一次資料から独立に確定でき、そのクラスで最小資源の問題が既知の道具に還元できないことが示せる場合。
2. **新しい事前固定データ**: 12 の探索的観察（動詞末尾節での freezing の不在、一致の半分の効果）を、HDT・GSD 以外のライセンス確認済みコーパスで、交絡（定性・既知性・有生性）を統制して事前固定し直せる場合。
3. **類型論データ**: 節間スクランブリングの許容範囲と、格の積み重ね／complementizing case の有無を語族単位で比較できるデータベースが入手できる場合（Grambank・AUTOTYP の該当変数の有無を未確認）。


---

<!-- SOURCE FILE: code/README.md -->

# code/ — Project #2 trade-off Round 1

Python 3 (tested 3.13.18), standard library only. Run from `round1-discovery/`.

| Script | Command | Output | What |
|---|---|---|---|
| t0_oldC_recheck.py | `python3 code/t0_oldC_recheck.py` | stdout | old candidate C closed form vs exhaustive enumeration |
| a1_local_vs_global.py | `python3 code/a1_local_vs_global.py` (~10 min) | out/a1_local_vs_global.json | chi of chain conflict graphs, SL_w feasibility, all sequential transducers with |Q|<=2 (d<=10), stacking |
| e1_dom_price.py | `python3 code/e1_dom_price.py` | stdout | DOM price of locality (illustrative distributions) |
| p1_german_agreement_timing.py | `python3 -I code/p1_german_agreement_timing.py <UD_German-HDT> <UD_German-GSD>` | out/p1_UD_German-*.json | pre-registered test (12), bootstrap seed 20261205 |

Note: in a1_local_vs_global.json the field `global_opt` = ceil(log2 d) is the fixed-length optimum; the variable-length
optimum used in 05 is ceil(log2(d+1)) - 1.

Data (not redistributed; aggregates only): UD_German-HDT @ 8c45e44, UD_German-GSD @ f223fbc (GitHub UniversalDependencies,
CC BY-SA 4.0): `git clone --depth 1 https://github.com/UniversalDependencies/UD_German-HDT`.
