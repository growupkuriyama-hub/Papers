# PROJECT2_HUMAN_GRAMMARS_ROUND2_FULL — One Rule Apart（Round 2 統合版）

2026-12-04〜05 JST。各ファイルを省略なしで連結。見出しのコメントに出典ファイル名を示す。コードは `code/` に別保存。


---

<!-- SOURCE FILE: 00_PROGRESS.md -->

# 00_PROGRESS — Project #2 Round 2 "One Rule Apart"

開始: 2026-12-04 22:40 JST / Claude Opus 5.5

## 履歴の復元
- 依頼書が入力とする `project2_round1_all.zip` は**今回のアップロードに含まれていなかった**（/mnt/user-data/uploads には依頼書 Markdown のみ）。取得を装わない。
- 代わりに、同じ作業環境に残っていた Round 1 の bundle `/home/claude/outputs/project2_round1.bundle`（sha256 bef660cf0a0d0ff50d3bf86e3b89d4dfba1b01c2fd2887567dfc8f82dac5b788）を使用。これは Round 1 で著者に添付し ZIP に同梱したものと同一ファイル。
  - `git bundle verify`: okay。前提 ref `04b687c40cabd6afaed7520426af65a8aa0ff37d`。
  - `git bundle list-heads`: `16013e22a37ce2c1beec58db46481cd04d2ad936 refs/heads/project2/possible-human-grammars-research`。
- `git ls-remote`（開始時）: main = 04b687c4…（変化なし）、研究ブランチはリモートに**存在しなかった**。
- main の shallow clone（HEAD 04b687c4）に bundle から fetch し、16013e22 が祖先であることを確認。

## 権限
- 今回は正規の手段（リポジトリ追加・push 権限要求）で書き込み権限が**付与された**（Round 1 では拒否）。
- `git push -u origin project2/possible-human-grammars-research` 成功。`git ls-remote` で 16013e22… がリモートにあることを確認（Round 1 の内容が初めてリモートに載った）。force push なし。

## 作業先
`research/project2-possible-human-grammars/round2-one-rule-apart/`（Round 1 のファイルは変更しない）

## 予定（依頼書 §10 の順）
1. Round 1 監査（Cor. A.2 の完成、包含の最小 n）・Φ_grade の反証・A1 の独立計算と証明
2. 処理器 M0–M3 の定義と全列挙（Sep 外も含む）
3. N1 の範疇モデルを定義・commit → m 小で探索 → 証明/反例
4. Dryer 五言語の原典監査、独立領域の PREREG と検証
5. A2、統合、敵対的監査、採点、判定

## commit / push 記録（全て push 成功、各回 `git ls-remote` で一致を確認）
- 7cd44f16 開始記録
- 3121d890 Round 1 監査・A1 定理と 3 実装
- d3d44589 処理器 M0–M2e、Φ_grade 反証、2×2 表
- d48beac1 N1 モデル定義（探索前）
- 26d57619 N1a/b/c 証明、有限語彙の非 CFL
- 707a1522 Dryer 五言語監査
- 33125bc7 PREREG（データ取得前）
- 4e8cf169 A2・文献・経験的結果
- b914cf52 プロトコル・結果（全再実行で出力一致）・統合・監査
- 以降: 判定・凍結文書・統合版（最終 SHA は最終返答と 13 に記載）

## 結論
- **NO-GO（凍結）**。採点 44 / 68 / 35（Round 1: 43 / 74 / 60）。
- 一番価値がある結果: Theorem C（06）。
- 依頼書の最終問いへの答え: 既存理論間の数学的対応を明らかにした段階（11）。

## 未完
- 一般の選択木（同種の複数項・型上昇・素性）、Steedman の忠実モデル。
- 2413 の 4 言語の一次資料（取得不能）。Shupamem（Nchare 2012）。
- 予想 B.1（c ≤ p_{M2a}）の証明。地域（macroarea）感度分析。
- 再開条件は 14_NEXT_PROMPT.md。


---

<!-- SOURCE FILE: 01_ROUND1_AUDIT.md -->

# 01 — Round 1 監査と訂正（2026-12-04）

読んだもの（Round 1 ブランチ上の原文）: `03_A_WORD_ORDER.md`（Lemma A.1〜Prop. A.5 の本文）、`code/e5_min_bx.py`、`code/e2_ccg_fibres.py`（rule_of / gen の定義）、`09`, `10`, `11`, `12`, `13`, `14`。Round 1 の統合版は Round 1 の bundle（verify 済み）から復元したブランチ上のものを使用。

## 1. 各結果の仮定・量化・依存関係

| 結果 | 量化・仮定 | 依存 | 監査結果 |
|---|---|---|---|
| Lemma A.1 (gap-sign) | ∀n, ∀d, ∀T。純一階 CCG の連鎖モデル（02 の記法）。 | なし | 正しい。証明は「k と k+1 を分ける節点はちょうど一つ」と「各部分木は位置ブロック」の二点で完結。 |
| Cor. A.2 | ∀n: fibre(d) = Sep_n ∩ IDes⁻¹(d)。単一語彙で一意なのは d 定数のときのみ | A.1, S&S Thm 2 | 前半は正しい。**後半（一般 n）は Round 1 で概略のみ → 下の §2 で完成**。 |
| Thm A.3 (1)–(3) | ∀n ≥ 1 | A.1 | 再読し正しいと判断。(2) ⊆ の「右端スラッシュ列の符号変化」論法、⊇ の σ1τ 分解とも欠落なし。 |
| Thm A.3 (4) | ∀n | S&S 2021 Thm 1–2 | [KNOWN]。 |
| Thm A.3 (5) | n ≤ 7 の計数のみ | — | [EXPERIMENT ONLY] のまま。 |
| Cor. A.4 | (a)⇔(d) ∀n; (b)⇔(d) は Knuth + 補順列; (c) は n=4 のみ | A.3, Knuth | 正しい。(b) の向きの規約を下 §3 で明示し、Round 2 で独立に計算確認（05）。 |
| Prop. A.5 | ∀k, n | なし | 正しい（初等的、既知の可能性大 — 新規性を主張しない）。 |
| E5 の分布 | n ≤ 7 | e2 の gen と同じ枠組み | Round 2 で**独立実装 3 種**（区間 DP・分解木公式・全括弧付け総当たり）で再計算し、n ≤ 8 の全順列・n ≤ 10 の分離順列で完全一致（09）。 |

## 2. Cor. A.2 後半の完成 [PROVED IN THIS RUN]
*Claim.* For n ≥ 1 and d ∈ {/,\}^{n−1}, the fibre Sep_n ∩ IDes⁻¹(d) is a singleton iff d is constant; the singletons are 12…n (d ≡ '/') and n…21 (d ≡ '\').
*Proof.* If d ≡ '/', Lemma A.1 gives pos(1)<pos(2)<…<pos(n), so π = 12…n; symmetric for '\'. If d is not constant (so n ≥ 3), pick k with d_k ≠ d_{k+1}. Let T₁ (resp. T₂) be the bracketing [1 [2 … [k−1 [ [k [k+1 k+2]] [k+3..n] ] ] …]] (resp. with [[k k+1] k+2] in place of [k [k+1 k+2]]), where [k+3..n] is right-branching and omitted if k+2 = n. Both are bracketings of [1,n] using only application and composition; with all six rules allowed, both are derivations. In T₁ the node splitting gap k has k on one side and {k+1,k+2} on the other, so k precedes k+2 iff d_k='/'. In T₂ the node splitting gap k+1 has {k,k+1} versus {k+2}, so k precedes k+2 iff d_{k+1}='/'. Since d_k ≠ d_{k+1}, the two orders differ, so the fibre has ≥ 2 elements. ∎

## 3. 包含が真になる最小の n（等号と真包含の範囲）
- n ≤ 2: Av(213,312) = Av(213) = Av(312) = Sep = S_n（全て等しい）。
- n = 3: Av(213,312) (4) ⊊ Av(213) (5) ⊊ Sep_3 = S_3 (6)。Av(213) ≠ Av(312)。
- n ≥ 4: さらに Sep_n ⊊ S_n（2413, 3142）。
- Round 1 の 11 §7.1-4 の「各包含は n ≥ 3 で真」は Mirror ⊂ Av(213) ⊂ Sep の鎖について正しい。Sep ⊂ S_n は n ≥ 4 から。訂正不要だが、上の表で明示した。
- 規約: 本研究の Stack 整列は**出力を n, n−1, …, 1（下位→上位）**にするもの。Knuth の通常の昇順整列は Av(231)。補順列 x ↦ n+1−x で Av(231) ↔ Av(213)。入力列は語順 π（左→右）そのまま。

## 4. Round 1 の誤り・弱点（訂正文書）
1. **Φ_grade（Round 1 の 11 §7.1-4）は偽**。最小 <B× 数 ≠ 「一要素ずつの非 LIFO 取り出し最小回数」。最小反例 π = 2314（05 で再現: c = 1, p_{M1} = 2）。[COUNTEREXAMPLE] として撤回する。
2. Round 1 の E5 は e2 と同じ枠組みでの計算だった（独立実装ではない）。Round 2 で独立に再現済み（数値は一致）。
3. Round 1 13 の「Proposition N1」は範疇モデルが未定義のままだった（「Steedman のオランダ語分析の範疇で」とのみ記述）。Round 2 の 06 でモデルを先に固定する。
4. Round 1 の 03 §3 の表の数値（Dryer）は Round 2 で再集計する（07, 10）。
5. 評価 43/74/60 は Round 2 の 13 で再計算する。


---

<!-- SOURCE FILE: 02_LITERATURE_AND_NOVELTY.md -->

# 02 — 一次文献・新規性監査（Round 2; 検索日 2026-12-04）

凡例: 本文 = ツール抽出で主要節を読んだ; [ABSTRACT ONLY]; [UNAVAILABLE]。逐語引用はしない。頁は抽出に現れたものだけ。

| 文献 | 状況 | 示したこと（本研究に関係する部分） | 今回との差 / 新規性への影響 |
|---|---|---|---|
| Steedman 2020, Language 96(3):618–660, doi:10.1353/lan.2020.0043 | 本文 10 万字（Round 1）、残り 2.5 万字は未読 | 分離可能性の普遍性。§5 (20) の導出注記で <B× を使う順序は e,f,h,i,m,q,u,v（Round 1 抽出）。語順交替の制御は語彙のスラッシュ型による | n=4 の「<B× 除外 = Cinque 14」は表に暗黙。一般 n・Av(213)・Catalan の明示なし（抽出範囲） |
| Stanojević & Steedman 2021, CL 47(1):9–42 | 本文（Round 1） + 検索要約 | CCG 導出 ↔ separating tree、Sep の全体（Thm 1–3）。§2.3: Cinque 型の固定語順は**語彙のスラッシュ型**（× = 交差合成のみ, ★ = 適用のみ）で交替を排除できる | 規則**部分集合**ごとのクラス（Av(213,312), Av(213), Av(312) 等）と Catalan は述べていない（確認範囲）。語彙スラッシュ型での制御と、規則一つの全体的除外は別の仕組み |
| Stanojević 2025 講演資料（GdR LIFT, "Linguistic Universals in Grammars and Language Models"） | 検索要約 | CCG 木 ↔ separating tree ↔ 分離順列 | 同上。後続でも規則部分集合の対応は見当たらず |
| Schiffer 学位論文（Leipzig, CCG の生成能力） | 検索要約 | Stanojević の結果を CCG と LTAG の依存木クラスの分離に利用 | B 側の背景 |
| Steedman 2022, "Combinatory Categorial Grammar"（moravcsik2.pdf） | 検索要約 | 前進・後退交差合成の型スキーマ（× スラッシュ型付き） | 06 の規則定義の参照 |
| Bose, Buss & Lubiw 1998; Shapiro & Stephens 1991 | 二次（Wikipedia） | separating tree、正規形（同符号の親子を禁じる） | **[KNOWN]**: 03 の Lemma 2.3（separating tree = 分解木の二分細分化） |
| arXiv 1904.04904（Separable Arnold snakes）Prop. 4.13–4.14 | 本文抜粋 | 分離順列の二分分解と二分 separating tree の全単射 | **[KNOWN]**: Lemma 2.3 と同内容。A1 の新しさは費用の局所性と公式だけ |
| Albert & Atkinson 2005（substitution decomposition）; arXiv 1204.0797; arXiv math/0611679 | 抜粋 | 分解木の一意性、expanded decomposition tree | [KNOWN] |
| Knuth（stack-sorting ⇔ Av(231)）; West 1990 | 二次 | 既知 | 05 の 2×2 表の基礎 |
| Nguyen & Sack 2023, *Poset Associahedra and Stack-sorting*, arXiv 2310.02512; Sack 2024 UCLA 学位論文 | [ABSTRACT ONLY] | broom poset の poset associahedron の h-ベクトルを stack-sorting で解釈 | 選択木（poset）上の「整列」とは別の問題（多面体の h-ベクトル）。Φ_tree の既知結果ではない |
| Medeiros 2018 ULTRA（Front. Psychol. 9:155）; 2021 lingbuzz 006229; Stack-Sorting Grammar（Nordlyd） | [ABSTRACT ONLY] | 中立語順 = 基底順序の 231 回避（単一スタック）、パーサとしての UG、産出の予測モジュール | 05 の「理解・下→上 = Av(213)」は Medeiros の提案の言い換え。産出側の 2×2 表を明示したかは未確認 |
| Cinque 2005; Abels & Neeleman 2012; Abels 2016; Cinque 2025 | [ABSTRACT ONLY] | 14 順序の移動導出、左右非対称性 | Round 1 から変化なし |
| Dryer 2018 + CLDF dryerorder @9f6b663 | データ本体 | 576 言語、101 語族、230 属（Round 2 で独立再集計し一致） | 10 |
| Mosel & Thiesen 2007, *The Teop sketch grammar* (ms., Kiel) | 本文抽出（§3.3, 5.2.3, 7.4, 7.9, 7.13, 7.18; 頁番号なし） | 数詞句・形容詞句は同格の句（独自の冠詞・一致・分離可能） | 07 |
| Jensen 1977 Yapese; Senft 1986 Kilivila; Costello 1969 Katu; Tryon 1967/68 Dehu | [UNAVAILABLE] | — | 07 |
| Nchare 2012（Shupamem） | [UNAVAILABLE] | — | 07 |
| Barbiers, Bennis & Dros-Hendriks 2017 (Linguistic Variation); Dros-Hendriks 学位論文 | [ABSTRACT ONLY] | 3 動詞群で 2-1-3 のみ不在（SAND） | PREREG で既知と宣言 |
| UD treebanks（German-GSD/HDT/PUD, Dutch-Alpino/LassySmall, Afrikaans-AfriBooms）, CC BY-SA 3.0/4.0 | データ本体 | — | 10（集計のみ保存） |
| Ferrer-i-Cancho ら（swap distance; arXiv 2404.14192, 2604.01938, 2604.26726） | [ABSTRACT ONLY] | swap 距離最小化 | 10 の競合モデル |
| Griffiths & Kalish 2007; Kirby, Dowman & Griffiths 2007 | 要約（Round 1） | — | 使用せず |

## 新規性判定（Round 2）
| 結果 | 正しさ | 新規性 |
|---|---|---|
| Thm A.3(2)（CCG−<B× = Av(213), 一般 n） | 証明済み（Round 1, 再監査） | 抽出範囲の文献に明示なし。n=4 は Steedman (20) に暗黙。S&S は語彙スラッシュ型で制御し規則部分集合のクラスを述べない → **[UNVERIFIED, likely new as a statement]** |
| A1（c の公式） | 証明済み | 構造（Lemma 2.3）は既知。費用の公式は CCG 固有で文献に見当たらない → 新規だが数学的に小さい |
| A2（GF, C_k 非遺伝性） | 証明・計算済み | 見当たらない。小さい |
| Thm N1a/b/c, Thm C（Σ_m） | 証明済み（簡約モデル） | 「同じ規則系が交差依存を生成し、動詞語順を Av(213) に制限する」という組合せの明示は見当たらない → **[UNVERIFIED, likely new]**。交差依存の生成自体は既知 |
| 2×2 表（理解/産出 × 方向） | Knuth からの系 | Medeiros の議論に含まれる可能性が高い → 新規性を主張しない |
| B1（独立処理器 = c）の否定 | 計算（n ≤ 7） | 否定的結果。新規性は問わない |


---

<!-- SOURCE FILE: 03_CANONICAL_COST_THEOREM.md -->

# 03 — A1: 標準分解木による最小後退交差合成数の完全特徴付け

状態: **[PROVED IN THIS RUN]**（正しさ）／新規性: 数学的には既知の構造（分離順列の分解木と separating tree の対応）からの短い帰結。CCG 特有の量としての公式は文献に見当たらないが網羅検索はしていない → [UNVERIFIED]。
計算検証: 3 実装（区間 DP / 分解木公式 / 全括弧付け総当たり）で n ≤ 8 の全順列（n ≤ 7 は総当たりも）、n ≤ 10 の全分離順列（206,098 個）で不一致 0（`code/r2_a1_cost.py`, 09）。ChatGPT 提案の公式と同一で、提案者の報告した n=3..7 の一致を独立に再現し n=10 まで拡張した。

## 1. Setting (model of Round 1, unchanged)
NOD 1 > 2 > … > n (1 highest). A *derivation* is a pair (T, d): T a binary tree whose nodes are label intervals [i,j] of [1,n] (leaves singletons, root [1,n], an internal node [i,j] split at k has children [i,k], [k+1,j]); d ∈ {/,\}^{n−1}. The word order π(T,d) is defined recursively: at node (i,k,j) the left part precedes iff d_k = '/'. Node (i,k,j) uses application if j = n and composition if j < n; it uses **<B×** iff j < n, d_k = '\' and d_j = '/'.
For π ∈ S_n, c(π) := min #(<B× nodes) over derivations with π(T,d) = π, and c(π) := ∞ if there is none.
This is a model of pure first-order CCG over a selection chain; it is not a model of CCG with type-raising, generalized composition, features, or multi-argument categories.

## 2. Separating trees and the canonical decomposition tree

**Lemma 2.1 (derivations = separating trees).** π(T,d) = π iff (a) d = IDes(π), i.e., d_k = '/' ⇔ pos(k) < pos(k+1), and (b) every node of T is a *position block* of π (its labels occupy consecutive positions). Conversely every T satisfying (b) gives π(T, IDes(π)) = π.
*Proof.* (⇒) (a) is Lemma A.1; (b) by induction on T. (⇐) Induction on nodes: if [i,j] is a block and its children L = [i,k], R = [k+1,j] are blocks, then in π either L entirely precedes R or vice versa, and L precedes R iff pos(k) < pos(k+1) (k ∈ L, k+1 ∈ R) iff d_k = '/', which is what the recursive definition does. ∎

A permutation σ of length ≥ 2 is ⊕-decomposable if σ = α ⊕ β with α, β nonempty (some prefix of positions carries the smallest values), ⊖-decomposable if σ = α ⊖ β. No σ is both: in α ⊕ β the first entry is smaller than the last, in α ⊖ β larger. A permutation is separable iff it is a single point or ⊕- or ⊖-decomposable with separable summands [KNOWN].

**Definition 2.2 (canonical signed decomposition tree D(π)).** For separable π: if n = 1, a leaf. If π is ⊕-decomposable, let π = α₁ ⊕ … ⊕ α_m (m ≥ 2) be its *finest* ⊕-decomposition (cut at every t with max of positions 1..t < min of positions t+1..n); the root has sign '+' and children D(α₁), …, D(α_m). Otherwise π = β₁ ⊖ … ⊖ β_m finest ⊖-decomposition, root sign '−'. Children are listed in **increasing label order** (for '+' this is also position order; for '−' position order is the reverse). Each αₛ is ⊕-indecomposable, hence a leaf or '−'-rooted: signs alternate along every edge between internal nodes. r(v) := largest label below v.

**Lemma 2.3 (separating trees = binary refinements).** The separating trees of π (binary trees satisfying (b)) are exactly the trees obtained from D(π) by replacing each internal node v with children u₁ < … < u_m (label order) by an arbitrary binary tree with leaves u₁, …, u_m in this order, all of whose internal nodes get v's sign; the sign of every node of the result equals its sign in the derivation (positive ⇔ d_k = '/').
*Proof.* "⊇": every node of such a refinement is a union of consecutive children of one D-node, hence a block; Lemma 2.1 applies. "⊆": let T be a separating tree; say its root is positive. Contract the maximal connected set of positive internal nodes containing the root; its frontier consists of blocks B₁ < … < B_m (label order), each a single label or a negative node, and π = π|B₁ ⊕ … ⊕ π|B_m because every contracted node places its left part first. Each π|Bₛ is a point or ⊖-decomposable, hence ⊕-indecomposable, so this is a decomposition into ⊕-indecomposables; such a decomposition must use every cut point of π (a cut inside Bₛ would make π|Bₛ ⊕-decomposable), so it is the finest one: B₁, …, B_m are the root children of D(π). Recurse into each Bₛ (its T-subtree is a separating tree of π|Bₛ). The negative case is symmetric. ∎

## 3. The theorem

**Theorem A1 (canonical decomposition cost).** For every n ≥ 1 and every π ∈ S_n:
- if π ∉ Sep_n then c(π) = ∞;
- if π ∈ Sep_n then
  c(π) = #{ v internal node of D(π) : sign(v) = '−', r(v) < n, pos(r(v)) < pos(r(v)+1) }.
Moreover, refining every negative node of D(π) by the left comb ((u₁ u₂) u₃ … ) u_m and every positive node arbitrarily gives an optimal derivation; the maximum number of <B× nodes over derivations of π is Σ_{v as above} (m_v − 1), m_v = number of children, attained by right combs.

*Proof.* Non-separable: no derivation (Lemma 2.1, or S&S Thm 1). Let π be separable; by Lemmas 2.1 and 2.3, derivations of π are exactly the binary refinements of D(π) with d = IDes(π). Consider a refinement node ν coming from a D-node v with children u₁ < … < u_m; ν covers u_s, …, u_t, splits at k = r(u_q) (between u_q and u_{q+1}) and has right end j = r(u_t).
1. v positive: d_k = '/', so ν is not <B×.
2. v negative: d_k = '\'. If t < m, then j = r(u_t) and j+1 is the least label of u_{t+1}; in a skew sum u_{t+1} precedes u_t, so pos(j+1) < pos(j), d_j = '\', and ν is not <B×. If t = m, then j = r(v) and ν is <B× iff r(v) < n and pos(r(v)) < pos(r(v)+1) — a condition w(v) ∈ {0,1} that depends on v and π only.
Hence cost = Σ_{v negative} w(v) · N(v), where N(v) = number of nodes of v's refinement that contain the last child u_m (the ancestors of u_m inside the refinement). For m ≥ 2, 1 ≤ N(v) ≤ m − 1, with N(v) = 1 for the left comb and m − 1 for the right comb. The refinements of different D-nodes are independent (each node of the refined tree is attributed to exactly one D-node, so nothing is counted twice), so the minimum is Σ w(v) and the maximum Σ w(v)(m_v − 1). Leaves contribute nothing; n = 1 gives c = 0. ∎

**Corollary A1.1 (inherited-sign form).** For a negative node v, let u be the first node on the path from v to the root (v included) that is not the last child (in label order) of its parent. Then w(v) = 1 iff u exists and its parent is positive. (If u does not exist, r(v) = n.) *Proof*: r(v) = r(u) and r(v)+1 is the least label of u's next sibling; the parent's sign decides their relative order. ∎

**Corollary A1.2.** {π : c(π) = 0} = Av(213) (consistent with Thm A.3(2); verified independently by computation for n ≤ 10).

**Corollary A1.3 (algorithm).** Given D(π), c(π) and an optimal derivation are computed in O(n) time. D(π) of a separable permutation can be computed in linear time by known algorithms (substitution / modular decomposition; not re-derived here — [KNOWN, citation to be fixed in 02]); our implementation uses a simple O(n²) recursion. For non-separable inputs the recursion detects failure and returns ∞.

## 4. Worked example: π = 2314
Positions: 2,3,1,4. D(π) = (+ (− (+ 2 3) 1) 4) in position order; in label order the negative node v has children {1} < {2,3}, r(v) = 3 < 4, pos(3) = 1 < pos(4) = 3 ⇒ w(v) = 1. No other negative node. c(2314) = 1. The optimal derivation: [[1 [2 3]] 4] with d = (\, /, /): node ([1],[2,3]) is <B× (d₁ = '\', d₃ = '/').

## 5. What A1 does and does not achieve
- It turns the Round 1 statistic (min #<B×) into an explicit local count on D(π); the proof is short and uses only the classical structure of separable permutations.
- It does **not** by itself explain anything linguistically; it is the T1 layer. The brief anticipated this; A1 is not counted as a flagship success.


---

<!-- SOURCE FILE: 04_GRADED_PERMUTATION_CLASSES.md -->

# 04 — A2: c による段階的クラスの代数・組合せ論

## 1. C_k は順列クラスか [COUNTEREXAMPLE for k ≥ 1]
C_k := {π ∈ Sep : c(π) ≤ k}。
- **C_0 = Av(213)** は順列クラス（パターン削除で閉じる）[PROVED: A.3(2)]。
- **C_1, C_2, C_3 はパターン削除で閉じない**（n ≤ 9 の全分離順列で検査、`code/r2_a2_classes.py`）。最小の反例（最初に見つかったもの）:
  - k=1: π = 524316（c = 1）からラベル 5 を削除すると 24315（c = 2）。
  - k=2: π = 6325417（c = 2）から 6 を削除 → 325416（c = 3）。
  - k=3: π = 328576419（c = 3）から 8 を削除 → 32576418（c = 4）。
- 原因: 削除でラベルが詰められると、ある負節点 v の r(v) と r(v)+1 の隣接関係が変わり、w(v) が 0 から 1 に変わりうる（03 Cor. A1.1 の「継承される符号」が変わる）。
- **言語学的帰結**: c は「要素を省いた部分構造の有標性は全体以下」という単調性を持たない。名詞句から修飾語を一つ省くと、残りの語順がより有標になりうる。c を有標性尺度として使うなら、この非単調性は予測として検証可能だが、直観に反する性質であり、c をそのまま「処理コスト」と読むことへの反証材料にもなる。

## 2. 二変数生成関数 [PROVED IN THIS RUN（導出）; 計算で n ≤ 10 一致]
F(z,q) = Σ_{n≥1} Σ_{π∈Sep_n} z^n q^{c(π)}。Cor. A1.1（負節点の費用は「最後の子でない最初の祖先の親の符号」で決まる）から、継承符号を状態にした文法:
- X := 「葉、または継承 '/' の負節点」の母関数、Y := 「葉、または継承 '\' の正節点」の母関数。
- X = z + q · Y/(1−Y) · (z + X²/(1−X))
- Y = z + X/(1−X) · (z + Y²/(1−Y))
- B₊ = X/(1−X) · (z + B₋), B₋ = Y/(1−Y) · (z + B₊), F = z + B₊ + B₋。
導出: 正節点の子は葉または負節点で、最後以外の子は継承 '/'、最後の子は親の継承を引き継ぐ。負節点も同様（継承 '\'）。負節点は継承が '/' のときだけ q を一つ持つ。根は継承 ⊥（費用なし）。
- 分母を払えば X, Y は多項式方程式系の解なので、F は各 q について z の**代数関数** [PROVED, 標準的]。
- 健全性検査（新規性ではない）: q = 0 で Catalan（1,2,5,14,…）、q = 1 で大シュレーダー（1,2,6,22,…）。
- 級数展開と全列挙（03 の分解木公式）が n ≤ 10 で完全一致。

## 3. 統計 [EXPERIMENT ONLY]
| n | 平均 c | 最大 c | 平均/n |
|---|---:|---:|---:|
| 5 | 0.578 | 2 | 0.116 |
| 7 | 1.033 | 3 | 0.148 |
| 10 | 1.746 | 5 | 0.175 |
平均/n は増加中で、線形の平均（平均 ~ αn）を示唆するが、極限は求めていない。

## 4. 線形時間アルゴリズム
分解木が与えられれば c(π) と最適導出は O(n)（03 Cor. A1.3）。分解木そのものの線形時間構成は既知のアルゴリズムに依拠（本ラウンドで書誌未確定 → [UNVERIFIED citation]）。非分離入力には ∞ を返す（拡張しない）。

## 5. 鏡像コスト
c_forward（>B× の最小数）は反転と全スラッシュ反転で c と入れ替わるだけの自明な鏡像で、新定理とは呼ばない。両者を同じ導出で同時に最小化できるかは未検査。

## 6. 評価
- 新しい数学: 「c の生成関数（継承符号の文法）」と「C_k の非遺伝性」。いずれも短く初等的。
- 言語学的価値: 非遺伝性は c を処理コストと読む解釈への問題提起になるが、独立データでの検証はない。
- **A2 単独では旗艦にならない。**


---

<!-- SOURCE FILE: 05_STACK_PROCESSING.md -->

# 05 — 処理機構との対応（Φ_grade の撤回と B1 の検査）

## 1. 規約（定義は比較の前に固定した）
- 入力: 語順 π を左から右へ一度だけ読む。処理器は各語の命令ラベル（選択連鎖上の位置）を知っている（この仮定を明示する）。
- 出力順: n, n−1, …, 1（最も深く埋め込まれた要素から。主要部はそれが選択するもの全てが出力された後でのみ出力）。
- 費用: shift と最上段 pop は 0。それ以外の操作は下記。p_M(π) = **offline** 最小総費用（0-1 BFS、`code/r2_processors.py`）。不可能なら ∞。online（先読みなし）の値と人間の処理時間を同一視しない。

| 機械 | 追加操作（費用） |
|---|---|
| M0 | なし（純 LIFO） |
| M1 | 最上段以外にある必要ラベル e を一つ取り出す（1） |
| M2a | 最上段を含まない連続区間で、上から読むと e, e−1, … となるものを一括出力（1） |
| M2a_len | M2a と同じで費用 = 区間長 |
| M2b | 連続区間で、下から読むと e, e−1, … となるもの（最上段を含むなら長さ ≥ 2）（1） |
| M2c | M2a ∪ M2b |
| M2d / M2e | M2a / M2c に「区間の語が入力で隣接していた」条件を追加（`code/r2_processors_contig.py`、M2 の結果を見た後に追加した探索的拡張、定義は実行前に固定） |
| M3 | 命令区間をなす chunk の shift-reduce（隣接区間の chunk を併合）。費用 = 「後から来た上位 chunk を、補部が未読の下位 chunk に併合する」回数 |

## 2. Φ_grade の撤回 [COUNTEREXAMPLE]
Round 1 の Φ_grade（最小 <B× 数 = 一要素ずつの非 LIFO 取り出し最小回数）は偽。最小反例 π = 2314（n=4 で最初の不一致、n ≤ 3 では一致）:
- 2, 3, 1 は 4 が読まれるまで出力できない（出力は 4 から）。スタック（下→上）= 2, 3, 1。4 を出力した後、3 は 1 の下、2 は 1 の下にあるので、M1 では取り出し 2 回が必要で、それより少なくはできない（BFS で確認: p_{M1}(2314) = 2）。
- 一方 c(2314) = 1（03 §4）。
- Round 1 の操作定義（「スタック最上段以外からの取り出し」）は M1 と読むのが自然で、曖昧性はない。別の操作に変えて旧予想を救ったことにはしない。

## 3. 全列挙の結果（n ≤ 7、Sep 外も含む全順列）
| 機械 | 受理集合 | 費用 0 の集合 | 分離順列上で p = c の数 (n=7, 1806 中) | 最小の不一致 |
|---|---|---|---|---|
| M0 | **Av(213)**（n ≤ 7 で一致） | Av(213) | 429（Av(213) のみ有限） | 213（c=1, p=∞） |
| M1 | **全順列**（非分離も受理） | Av(213) | 994 | 2314（c=1, p=2） |
| M2a | 全順列 | Av(213) | 1239 | 3214（c=1, p=2） |
| M2a_len | 全順列 | Av(213) | 994 | 2314 |
| M2b | 全順列 | Av(213) | 1284（p < c も 9 件） | 2314 |
| M2c | 全順列 | Av(213) | 1514（p < c も 9 件） | 34215（c=1, p=2） |
| M2d | 全順列 | Av(213) | 1183 | 3214 |
| M2e | 全順列 | Av(213) | 1476 | 34215 |

非分離順列の費用: p_{M2a}(2413) = p_{M2a}(3142) = 1 — 分離順列の「有標」順序（c=1）と同じ費用。

### 観察 [EXPERIMENT ONLY, n ≤ 7]
- 全ての機械で「費用 0 の集合 = Av(213)」— これは M0 が Av(213) を受理すること（Knuth の定理の補順列版、[KNOWN]）の言い換えで、新しくない。
- M1, M2a, M2a_len, M2d では分離順列上で常に p ≥ c（c は下界）。M2b/c/e では p < c の順列がある。
- **予想 B.1** [CONJECTURE]: ∀π ∈ Sep: c(π) ≤ p_{M2a}(π) ≤ p_{M1}(π)。部分的論証: c の各寄与節点 v（負、w(v)=1）について、r(v)+1 が v の全要素の後に読まれるので、そのとき v は全てスタック上にあり、子 u_m（最大ラベル）が u_1 の下にある。したがって r(v) の出力は非最上段操作を要する。異なる v で同じ r(v) をもつ入れ子の場合（最後の子の鎖で r が共有される場合）に別の証人を割り当てる必要があり、そこが未完。

## 4. 不一致の構造的原因（最小反例 34215 の分析）
π = 34215: D(π) = (+ (− (+ 3 4) 2 1) 5)。負節点 v の子は（ラベル順）{1}, {2}, {3,4}、r(v) = 4 < 5、w(v) = 1 で c = 1。
- CCG: 左くし ((1 2) (3 4))。[1,2] の併合は右端 2 が v の子境界なので <B× ではない（費用 0）。費用は v 全体を閉じる一回だけ。
- スタック: 4 を読んだ後のスタックは 3, 4, 2, 1。5 を出力した後、[3,4] の取り出しと、1 の下にある 2 の取り出しで、M2c でも 2 回かかる。
- 原因: スタック費用は**個々の要素（あるいはスタック上の並びの反転）ごと**に課金され、CCG の費用は**意味的に閉じた構成素（負節点）ごと**に課金される。CCG では、合成によって「2 1」という語順の反転が意味的な chunk の内部に吸収され、無料になる。
- したがって c と一致する処理器は、**命令区間（意味単位）を chunk として保持し、chunk 単位で統合する**処理器（M3）でなければならない。M3 の費用定義は <B× の条件の言い換えになり、依頼書 §4.2 が禁止する「処理器を分解木そのものとして定義する」型に該当する。**M3 での一致は説明として数えない** [FAILED ROUTE as explanation]。

## 5. B1 の判定
- **旗艦候補 B1（独立処理器で「受理 = Sep、費用 0 = Av(213)、費用 = c」）: 否定的**。独立に定義した M0–M2e の 7 機械のいずれも、(i) 非分離順列を受理するか（M1–M2e）、Sep の大部分を拒否するか（M0）、(ii) 分離順列上で c と一致しない。
- 残る正の関係: (a) 費用 0 の層は単一スタック（Knuth/Medeiros）と一致する — Round 1 Cor. A.4 と同じで既知の延長。(b) c は M1/M2a 費用の下界である予想（n ≤ 7）。
- **重要な副産物**: スタック処理の費用は 2413/3142 を「有標の分離順序」と区別しない（いずれも費用 1）。分離可能性という外側の境界は、少なくともこれらのスタック処理器からは導けない。Dryer のデータで tier3（非分離、2413 が 5 言語）が tier2（0.75 言語/順序）より多いという非単調性と整合的に見えるが、これは既に見たデータへの事後的な照合であり検証ではない（10 参照）。

## 6. 認知的解釈（文献の範囲で）
- 左から右の逐次処理・補部完了後の統合・LIFO は Medeiros（ULTRA 2018, Stack-Sorting Grammar）が提案済み [ABSTRACT ONLY]。
- 処理方向を逆（右から左）にすると、Av(213) と Av(312) が入れ替わる（鏡像）。
- **単一 LIFO スタックの 2×2 表** [PROVED: Knuth の定理と逆元・補・反転の対称性から; n ≤ 7 で計算確認 `code/r2_production_stack.py`]:

| | 下位→上位の順 (n,…,1) | 上位→下位の順 (1,…,n) |
|---|---|---|
| **理解**（語順を読み、意味の順に整列） | **Av(213)**（類型論の核） | Av(231) |
| **産出**（意味の計画順を受け取り、語順を出す） | Av(132) | **Av(312)**（核の鏡像） |

  4 つの組合せはそれぞれ異なるカタラン類を与え、類型論の核 Av(213) と一致するのは「理解・下から上への解釈」だけ。自然な「上から計画して左から話す」産出モデルは、核の**鏡像** Av(312) を予測する。
- したがって、非対称性を時間方向から導くには、**なぜ理解側の制約が語順の可能性を決め、産出側の制約は決めないのか**という独立の根拠が要る。今回この根拠は得られていない [未解決]。これは Medeiros が処理器（パーサ）として UG を定式化した選択と同じ問題であり、新しい説明ではない。


---

<!-- SOURCE FILE: 06_SELECTION_TREES.md -->

# 06 — 選択連鎖から項を伴う選択木へ（N1）

## Part I — モデル定義（探索の前に固定し commit した; 2026-12-04）

これは**数学的に簡約したモデル**であり、Steedman のオランダ語分析の忠実な再現ではない。参照点: Steedman 型の分析では知覚動詞が `((S\NP1)\NP2)/VP`、最下位動詞が `VP\NP3` を持ち、一般化前進交差合成 >B× で動詞群を作り、後退適用で NP を消費する（S. Clark の講義資料 Cambridge L107 lect4 の導出例; Steedman 1985 は本文未読 [ABSTRACT ONLY]）。忠実モデルでは上位動詞が下位動詞の主語 NP を自分の項として取る（繰り上げ）。簡約モデルでは各 NP_i を V_i の項とする。

### I.1 選択構造 Σ_m
- トークン: V_1, …, V_m, N_1, …, N_m（全て区別される）。
- 選択木: V_i → N_i（全 i）、V_i → V_{i+1}（i < m）。根は V_1。部分順序（支配）: V_1 > V_2 > … > V_m、V_i > N_i。
- 「同じ選択構造を実現した」とは、導出の関数–項構造が上の選択木と一致すること（V_i が N_i と V_{i+1} の投射を項に取る）。**実装 1** は原子を i で添字付けする（X_i, N_i）ことで型レベルで保証し、**実装 2** は意味項を構成して依存対を照合する。

### I.2 語彙範疇の族 Λ_m（語彙の自由度）
- V_i (i < m): `(X_i a N_i) b X_{i+1}`（補部を先に取る）または `(X_i b X_{i+1}) a N_i`（NP を先に取る）、a, b ∈ {/, \}。計 8 通り。
- V_m: `X_m a N_m`、a ∈ {/, \}。
- N_i: 原子 `N_i`。
- 語彙範疇は語ごとに上の集合から一つ選ぶ（語彙多義 = 和集合）。型上昇・素性・空範疇・交換は**なし**。

### I.3 規則（型スキーマ）
範疇を (頭, [外側から順の項列]) で表す。例 `(X\N)/Y` = (X, [/Y, \N])。
- 前進適用 `>`: X/Y · Y ⇒ X。後退適用 `<`: Y · X\Y ⇒ X。
- 前進合成 次数 d ∈ {1,2}: X/Y · (…(Y|₁Z₁)…|_d Z_d) ⇒ (…(X|₁Z₁)…|_d Z_d)。結果の項列 = 二次関数子の項列 + 一次関数子の残り。
- 後退合成 次数 d: (…(Y|₁Z₁)…|_d Z_d) · X\Y ⇒ (…(X|₁Z₁)…|_d Z_d)。
- 調和 = 二次関数子の d 個のスラッシュが全て一次のスラッシュと同方向。それ以外（混在を含む）= 交差。
- **R_all** = 適用 + 前進/後退 × 調和/交差 × 次数 1, 2。
- **R_core** = R_all から**後退交差合成（次数 1, 2、混在を含む）**を除いたもの。次数 1・連鎖では Round 1 の <B× の除外と一致。
- R_harm = 交差合成を全て除いたもの（比較用）。
- 成功 = 全トークンを一度ずつ使い、最終範疇が原子 X_1。

### I.4 検査する命題
- **N1a**: ∀m, `N_1 … N_m V_1 … V_m` ∈ L_m(R_core)（意味対応 N_i ↔ V_i を保存）。
- **N1b**: 動詞への射影 π_V(L_m(R_core)) ⊆ Av_m(213)。逆包含も検査。
- **N1c**: π_V(L_m(R_all)) ⊆ Sep_m。逆包含も検査。
- **木での gap-sign**: 単一語彙で V_i と V_{i+1} の相対順序が b_i に固定されるか、N_i と V_i の順序が a_i に固定されるか（壊れる最小例を探す）。
- **非 CFL**: 添字なしの有限語彙 G_fin（`v_x := (S\N_x)/S`, `w_x := S\N_x`, `n_x := N_x`, x ∈ {a, b}）について、L(G_fin, R_core) ∩ n⁺ v* w が交差対応の言語と一致するか（m ≤ 5 で検査）。一致すれば準同型と正則交差で copy 言語に写り非文脈自由になるが、全 m での一致は証明が必要。

探索範囲: 実装 1（部分集合 DP による全導出の生成）は m ≤ 4（可能なら 5）、実装 2（全 (2m)! 語順に対する CKY 構文解析＋意味項照合）は m ≤ 4。サンプリングはしない。

## Part II — 結果（定義を固定した後に実行・証明）

### II.1 計算（`code/r2_n1_trees.py`, `code/r2_n1_m5_and_fin.py`）
| m | L_m(CORE) | L_m(ALL) | L_m(HARM) | π_V(CORE) | π_V(ALL) | 交差依存 ∈ CORE / HARM | 実装 1 = 実装 2 |
|---|---:|---:|---:|---|---|---|---|
| 1 | 2 | 2 | 2 | Av₁(213) | Sep₁ | ✓ / ✓ | ✓ |
| 2 | 16 | 20 | 12 | Av₂(213) | Sep₂ | ✓ / ✗ | ✓ |
| 3 | 180 | 336 | 72 | **Av₃(213)**（5） | **Sep₃**（6; 213 を含む） | ✓ / ✗ | ✓ |
| 4 | 2340 | 6960 | 432 | **Av₄(213)**（14） | **Sep₄**（22） | ✓ / ✗ | ✓ |
| 5 | 32044 | 156176 | — | **Av₅(213)**（42） | **Sep₅**（90） | ✓ / — | 実装 1 のみ |
- 実装 1（添字付き原子による全導出の生成）と実装 2（添字なし原子で全 (2m)! 語順を CKY 構文解析し、意味依存対 {(V_i,N_i),(V_i,V_{i+1})} と根 V_1 を照合）は m ≤ 4 で言語が完全一致（差 0）。m=5 は実装 1 のみ（10! の CKY は実行していない）。
- HARM の動詞射影は m=3, 4 で 4, 8 個（= Mirror の大きさ）。

### II.2 定理
**Lemma N.0 (verb intervals and verb gap-signs).** In every derivation in the Σ_m model (any rule set), the set of verbs of every constituent is a command interval [i..j], and at every node whose two children both contain verbs, with verb sets [i..k] and [k+1..j], the left-in-command part [i..k] is the functor, its outermost argument is (b_k, X_{k+1}), and it linearly precedes the other part iff b_k = '/'. For every N_i, N_i is on side a_i of the constituent containing V_i that consumes it. Hence all slashes are recoverable from the word order (the gap-sign invariance of Lemma A.1 **survives** in Σ_m).
*Proof.* Only V_{i−1} takes X_i as an argument, and only V_i takes N_i; atoms are indexed. A constituent has a single head; if it contained V_i and V_{i+2} but not V_{i+1}, the projection of V_{i+2} (head X_{i+2}) could only have been consumed by V_{i+1}. So verb sets are intervals. At a node joining verb sets [i..k] and [k+1..j], the part containing V_{k+1} has head X_{k+1} (its highest verb), which only V_k can consume; the other part (head X_i) cannot be an argument of the part containing V_{k+1}. So [i..k] is the functor and its outermost argument must be X_{k+1} with slash b_k; forward iff '/'. N_i is atomic and is consumed alone by application in direction a_i. ∎
（木で gap-sign が壊れる最小例は、このモデルの中には存在しない。壊れるには、同種の複数項・型上昇・語彙素性などモデル外の自由度が必要。）

**Theorem N1b [PROVED IN THIS RUN].** For every m ≥ 1, π_V(L_m(R_core)) = Av_m(213).
*Proof.* "⊆": suppose verbs a<b<c appear as V_b, V_a, V_c. Apply the proof of Thm A.3(2) ⊆ to the tree obtained from the derivation by keeping only nodes whose two children both contain verbs (by Lemma N.0 this is a binary bracketing of [1..m] with node signs b_k). Case (i) is impossible because constituents are contiguous strings. In case (ii) we obtain a node (μ or some Y_t) splitting at a gap e with b_e = '\' whose right part has verb set [e+1..e'] with e' < m and b_{e'} = '/'. That right part contains V_{e'} but not V_{e'+1}, so its category still contains the argument ('/', X_{e'+1}); hence it is not atomic, the node is a backward composition, and its secondary functor contains a '/' slash: it is a backward crossed composition, excluded from R_core. "⊇": given π ∈ Av_m(213), take the chain derivation of Thm A.3(2). Give every V_i (i<m) the NP-first category (X_i b_i X_{i+1}) a_i N_i with a_i = '\' and V_m the category X_m\N_m, write N_i immediately before V_i, and first apply each V_i to N_i by '<'. This yields exactly the chain categories X_i b_i X_{i+1} and X_m, and the chain derivation then proceeds unchanged with the same rules. ∎

**Theorem N1c [PROVED IN THIS RUN].** For every m ≥ 1, π_V(L_m(R_all)) = Sep_m.
*Proof.* "⊆": by Lemma N.0 the verb-projected tree is a binary bracketing of [1..m] all of whose nodes are position blocks of the projected order, so the projection is separable (Lemma 2.1 of 03). "⊇": the same NP-adjacent embedding of the chain derivation with all rules (S&S Thm 2). ∎

**Theorem N1a [PROVED IN THIS RUN].** For every m ≥ 1, N_1 … N_m V_1 … V_m ∈ L_m(R_core) with the correct function–argument structure, using composition of degree ≤ 2 only, and no derivation in L_m(R_harm) yields it for m ≥ 2 [EXPERIMENT ONLY for the negative part, m ≤ 4].
*Proof (construction).* V_i := (X_i\N_i)/X_{i+1} (i<m), V_m := X_m\N_m. By induction, V_1 … V_k composes to (X_1, [/X_{k+1}, \N_k, …, \N_1]) by forward composition of degree 2 with V_k (secondary slashes '/', '\' — mixed, hence forward crossed, allowed in R_core); composing with V_m (degree 1, forward crossed) gives (X_1, [\N_m, …, \N_1]); backward applications consume N_m, …, N_1 from right to left. ∎

**Theorem N1-fin (weak capacity of the core) [PROVED IN THIS RUN; known in substance].** Let G_fin have the finite lexicon n_x := N_x, v_x := (S\N_x)/S, w_x := S\N_x (x ∈ {a,b}) and rules R_core (degree ≤ 2). Then L(G_fin) ∩ n⁺v*w = { n_{x_1}…n_{x_m} v_{x_1}…v_{x_{m−1}} w_{x_m} : m ≥ 1, x_i ∈ {a,b} }, hence L(G_fin) is not context-free.
*Proof.* (⊇) the construction of N1a. (⊆) In a string of the regular set, NPs precede all verbs. (1) Verb-only constituents: by induction, a constituent spanning v_{y_i} … v_{y_j} has category (S, [/S, \N_{y_j}, …, \N_{y_i}]) and one spanning v_{y_i} … v_{y_{m−1}} w_{y_m} has (S, [\N_{y_m}, …, \N_{y_i}]): a backward rule would need a first argument \S, which no verb category has; a forward application would need an atomic S on the right, impossible without NPs; forward composition has degree ≤ 2, so the right part is a single v, a single w, or "v w", and the result keeps the stated form. (2) An NP can only be consumed by backward application by a constituent whose outermost argument is \N; a constituent containing verbs but not w has outermost argument /S; a constituent containing NPs and verbs is contiguous and therefore contains v_{y_1}, so it contains the whole verb block. Hence NPs are consumed only after the whole verb block has category (S, [\N_{y_m}, …, \N_{y_1}]), from right to left, forcing x_m = y_m, …, x_1 = y_1. (3) The homomorphism n_x ↦ x, v_x, w_x ↦ x̄ maps the intersection onto { u ū : u ∈ {a,b}⁺ }, which is not context-free; CFLs are closed under intersection with regular sets and homomorphisms. ∎ 計算でも m ≤ 6 で一致（余分 0、欠落 0）。
既知性: 「交差合成をもつ CCG は非文脈自由言語を生成する」こと、オランダ語分析が前進交差合成だけを使うことは既知（Steedman 1985; Vijay-Shanker & Weir — 本文未確認）。新しいのは、**同じ規則系 R_core が同時に動詞語順を Av(213) に制限する**ことを証明した点（Thm N1b と組み合わせて）。

### II.3 まとめ（旗艦候補 C の到達点）
**Theorem C (Σ_m, simplified model).** The rule system R_core (all CCG rules of degree ≤ 2 except backward crossed composition) (i) generates arbitrarily long cross-serial dependencies with the correct predicate–argument structure, and with a fixed finite lexicon a non-context-free language; (ii) restricts the order of the verbs of the selection spine to exactly Av(213) — the same class as Cinque's U20 orders at n=4 and the Dutch three-verb-cluster gap at n=3; (iii) adding backward crossed composition enlarges the verb projections to exactly Sep.
- 成立範囲: 簡約モデル Σ_m（NP_i は V_i の項、項は一つずつ、型上昇なし、素性なし、次数 ≤ 2）。一般の選択木（項数 r ≥ 2 の分岐、同種の複数項）は未検査。Steedman の忠実モデル（上位動詞が下位の主語を取る繰り上げ範疇）は未検査。
- 一般の選択木 Φ_tree: 検査していない。Σ_m で gap-sign が保存されたのは「各範疇が異なる原子を一つずつ選択する」からで、同じ範疇の二項（二重目的語など）では保存されない可能性が高い [CONJECTURE]。


---

<!-- SOURCE FILE: 07_DRYER_COUNTEREXAMPLES.md -->

# 07 — Dryer の非分離順序 2413（Num-N-Dem-A）五言語の監査

規約: 1=Dem, 2=Num, 3=A, 4=N。2413 = Num-N-Dem-A。データ: cldf-datasets/dryerorder @9f6b663（CC-BY-4.0）。各言語の典拠は CLDF の Source 欄から取得（Dryer 自身の引用頁）。
判定の四分類: 真正の反例 / 別構造の実例 / データ不足 / 分析係争中。**CCG の予測に合うかどうかを判定基準に使わない**。原典の文法書が自分で与えている分析・診断だけを根拠とする。

| 言語 | Glottocode | 語族・属 | Dryer の典拠（頁） | Dryer の他のコード | 取得状況 | 判定 |
|---|---|---|---|---|---|---|
| Katu | east1236 | Austro-Asiatic・Katuic | Costello 1969, *The Katu noun phrase*, Mon-Khmer Studies 3:21–35（pp. 22, 34） | 数詞類別詞あり | Mahidol RILCA の PDF の所在は確認したが取得失敗（サイト側エラー）[UNAVAILABLE] | **データ不足** |
| Yapese | yape1248 | Austronesian・Yapese | Jensen 1977, *Yapese Reference Grammar*（pp. 153, 166, 168） | 形容詞は動詞でない; NRel & NAdj; 数詞類別詞なし | 公開版（CC BY-NC-ND, ScholarSpace）の存在は確認、取得はブラウザ検査で阻止 [UNAVAILABLE] | **データ不足** |
| Kilivila | kili1267 | Austronesian・Oceanic | Senft 1986, *Kilivila* (Mouton Grammar Library 3)（p. 105） | 形容詞は動詞でない; 数詞類別詞あり | 非公開書籍 [UNAVAILABLE] | **データ不足** |
| Teop | teop1238 | Austronesian・Oceanic | Mosel & Thiesen 2007, *The Teop sketch grammar* (ms., Kiel)（p. 97）; Mosel & Spriggs 1992 | 数詞類別詞なし | 公開 PDF（Surrey SMG）を取得。§3.3, §5.2.3, §7.4, §7.9, §7.13, §7.18 を抽出で読んだ。頁番号は抽出に現れず p. 97 は未照合 | **別構造の実例（文法書自身の分析）／ただし基準の一様適用は未検査** |
| Drehu | dehu1237 | Austronesian・Oceanic | Tryon 1968, *Dehu Grammar*, Pacific Linguistics B-7（pp. 60–61） | 数詞類別詞なし | ANU Open Research / SEAlang の公開版を探したが所在を特定できず [UNAVAILABLE] | **データ不足** |

## Teop の詳細（取得した唯一の一次資料）
- 文法書の基本型: 冠詞 + 名詞 + 指示詞。数詞句は名詞の前、形容詞句は名詞の後（§3.3, §7.18）。
- **数詞句**は独自の冠詞をもつ同格（appositional）の句で、目的語機能では [ART N] が [ART NUM] の同格として扱われる（§7.4）。例: *a bua si tom magee bari*「これら二人の小さな友人」— 数詞が独自の冠詞をもち、指示詞は主要部の後。
- **形容詞句**は名詞類に一致する冠詞で導入される独立の句で、名詞との間に指示詞や前置詞句が入りうる（§7.13）。文法書自身が「同格の修飾句」と呼ぶ（§7.18）。例: *a bua kiu a bua mataa*「二つの良い仕事」では数詞が形容詞句の中で繰り返される。
- 取得したテキストには、数詞・名詞・指示詞・形容詞の四要素が一つの名詞句で同時に現れる例は**なかった**。Dryer の 2413 は対ごとの順序（Num<N, N<Dem, Dem<A）から再構成された可能性が高い（要照合）。

### 判定の根拠と限界
- 判定は「形容詞句・数詞句は名詞句の内部の選択連鎖（Dem>Num>A>N）の要素ではなく、同格の別の句である」という**文法書著者の**分析による。CCG を守るための再分析ではない。
- しかし「同格の修飾句は U20 の対象外」という基準を採用するなら、**同じ基準を他言語にも一様に適用**しなければならない（例: 冠詞を伴う多重限定の言語、形容詞が関係節標識を伴う言語）。その対照検査は今回行っていない。一様に適用すると Cinque/Dryer の他の順序の数え方も変わる可能性がある。
- したがって Teop は「別構造の実例」と判定するが、全称命題「選択連鎖の中立語順は全て Sep」の**防衛には使えない**（基準の一様適用が未検査）。

## 全体の結論
- 5 言語中 1 言語（Teop）が別構造の実例（条件付き）、4 言語がデータ不足。**真正の反例として確定した言語はない。真正の反例が存在しないことも確定していない。**
- 「Sep が厳密な普遍性である」という全称命題は、**未決**のまま（反証も支持もされていない）。取得不能は反例の排除ではない。
- Round 1 の「2 語族以上で反証」という基準は全称命題には不適切だった（依頼書の指摘どおり）。全称命題としては、真正の反例が一つ確定すれば偽。

## Shupamem（Nchare 2012）
- Nchare 2012（NYU 学位論文）は今回取得していない [UNAVAILABLE]。Steedman 2020 の記述（19 順序、(28t) 未解決、素性 ±F の使用）は Round 1 で抽出済み。
- 純モデルの限界（Round 1 E2）は「言語内の語順集合を、語彙のスラッシュの箱と言語全体の規則集合だけで表す」ことの限界。Steedman の分析は語彙素性で規則適用を制御しており、これは各順序に自由な素性を割り当てるベースラインとの区別が必要。今回は Steedman の素性体系の本文（§5 の後半）を読めていないため、どこまでが原理的制約でどこからが記憶かを切り分けられなかった [未完]。
- 言語内の語順集合と言語間の優勢順序頻度は別のデータ。Shupamem の 19 順序は Sep 内（非分離 2 つを欠く）で、Av(213) の外の順序を 7 つ含む（Round 1 E3）。二層仮説では「<B× を持つ言語」となるが、それ自体は予測ではなく記述。


---

<!-- SOURCE FILE: PREREG.md -->

# PREREG — 独立領域の検証仕様（データを見る前に固定、2026-12-04）

**これは本研究内部での事前固定であり、外部機関への事前登録ではない。** 本ファイルを commit した後にのみ treebank を取得・集計する。変更した場合は探索的と明記し、新しい holdout を要求する。

## 1. 対象領域
西ゲルマン語の**節末三動詞群**（定形助動詞 + 非定形助動詞 + 語彙動詞）の語順。Universal Dependencies (UD) の treebank から抽出する。
- 使用 treebank（GitHub UniversalDependencies, 取得時の HEAD を記録）: UD_German-GSD (f223fbc3), UD_German-HDT (8c45e446), UD_German-PUD (d9c3dfb7), UD_Dutch-Alpino (cc9c460a), UD_Dutch-LassySmall (75b44e6d), UD_Afrikaans-AfriBooms (ba0bd435)。
- ライセンスは取得後に各 LICENSE で確認。コーパス本体は commit しない（集計値と抽出コードのみ）。

## 2. 選択階層（NOD）の言語学的根拠
上位の動詞が下位の動詞の形態（定形/不定詞/分詞）を選択する。動詞群研究の標準の番号付け（1 = 階層最上位）に従う: 1 = 定形の助動詞、2 = 非定形の助動詞（法助動詞・完了・受動）、3 = 語彙動詞。この判定は語順を見ずに形態と依存関係だけで行う。
既知の結果の宣言: オランダ語方言の SAND では 2-1-3 が不在と報告されている（Barbiers, Bennis & Dros-Hendriks 2017; Round 1 で既に参照）。標準語の treebank での分布は本プロジェクトでは**未見**。したがって P1 は既知パターンの**コーパスでの再現検査**であり、新規予測ではない。

## 3. 標本単位と抽出規則（すべて事前固定）
- 各文の各トークン V（UPOS ∈ {VERB, AUX}）について、deprel ∈ {aux, aux:pass} の依存要素がちょうど 2 個（A, B）、かつ cop 依存要素がないもの。
- V, A, B の 3 語が**連続する 3 位置**を占める（間に他のトークンがない）。
- A, B のうち**ちょうど一つ**が VerbForm=Fin。それを 1、もう一方を 2、V を 3 とする。V が VerbForm=Fin なら除外。両方 Fin・両方非 Fin は除外。
- 語順を (1,2,3) の順列として記録。標本単位はトークン（出現）。同一文に複数あれば全て数える。
- 四動詞群（aux 依存要素 3 個、連続）は件数のみ記録（非定形助動詞間の階層判定規則を事前に固定できないため、検定に使わない）。

## 4. 予測と反証条件
n=3 では Sep = S_3 なので、分離可能性の硬い予測（P1 の外側）は検査できない。検査できるのは核 Av(213) と規則段階。
- **P1（核, n=3）**: 各 treebank（抽出件数 ≥ 100）で 213 の割合 ≤ 1%。**反証条件**: 抽出件数 ≥ 100 のいずれかの treebank で 213 の割合が 2% を超える（生データで判定。注釈誤りの点検は最大 20 例まで行い別途報告するが、主判定は生データ）。
- **P2（段階, n=3）**: tier0 = {123,132,231,321}（交差合成不要）, tier1 = {312}（>B× のみ）, tier2 = {213}（<B× を要する）。c に基づく予測は **f(213) ≤ f(312)**（c(213)=1 > c(312)=0）。tier0 > tier1 は c からは予測されない（c=0 同士）ので主要指標にしない。
- **競合モデル**: (i) swap 距離モデル（Ferrer-i-Cancho ら）: 各 treebank の最頻順序からの隣接交換距離が小さいほど頻度が高い。(ii) 一様 Av(213)。(iii) Mirror（tier0 のみ）。
- **主要指標**: 各モデルが予測するペアワイズの大小関係（swap: d(o₁)<d(o₂) ⇒ f(o₁) ≥ f(o₂) の全ペア; c モデル: 全 o ≠ 213 について f(o) ≥ f(213)、および f(312) ≥ f(213)）のうち、観測で満たされる割合。統計検定はしない（件数が treebank ごとに大きく異なり、独立性も仮定できないため記述統計にとどめる）。
- 言語ごとの分母（抽出件数）を必ず示す。頻度 0 は文法的禁止を意味しない。

## 5. 欠測・偏り
- UD の aux 付与方針は treebank ごとに異なりうる（法助動詞を VERB+xcomp とする treebank では三動詞群が抽出されない）。抽出件数が少ない treebank は判定不能とする。
- 書き言葉コーパスであり、方言・話し言葉の変異は反映しない。


---

<!-- SOURCE FILE: 08_EXPERIMENT_PROTOCOL.md -->

# 08 — 実験プロトコル（Round 2）

環境: Python 3（標準ライブラリのみ）。乱数を使うのは `r2_dryer_models.py` のブートストラップだけ（seed 20261204）。出力は `code/out/`。各実験の定義は実行前に固定した。事後追加の実験はその旨を記す。

| ID | スクリプト | 目的 | 固定した定義 | 範囲 | 種別 |
|---|---|---|---|---|---|
| R2-A1 | `r2_a1_cost.py 8 10` | c(π) の 3 独立実装の一致（区間 DP / 分解木公式 / 全括弧付け総当たり） | 03 §1 | 全順列 n ≤ 8（総当たり n ≤ 7）、分離順列 n ≤ 10 | 事前（ChatGPT 案の公式の検証） |
| R2-B | `r2_processors.py 7` | 処理器 M0, M1, M2a, M2a_len, M2b, M2c の offline 最小費用と c の比較 | 05 §1（実行前に固定） | 全順列 n ≤ 7（Sep 外を含む） | 事前 |
| R2-B' | `r2_processors_contig.py` | M2d, M2e（入力隣接ブロック条件） | 05 §1 | 全順列 n ≤ 7 | **事後追加**（R2-B の結果を見て追加、定義は実行前に固定） |
| R2-B'' | `r2_production_stack.py` | 産出側スタックの生成可能集合 | 05 §6 | n ≤ 7 | 事後追加（05 の記述の検証） |
| R2-N1 | `r2_n1_trees.py 4 4` | Σ_m の CORE/ALL/HARM 言語、動詞射影、交差依存、2 実装の一致 | 06 Part I（commit d48beac1 で実行前に固定） | 実装 1: m ≤ 4、実装 2: 全 (2m)! 語順 m ≤ 4 | 事前 |
| R2-N1' | `r2_n1_m5_and_fin.py` | m = 5（実装 1 のみ）、有限語彙 G_fin の交差対応 | 06 Part I | m = 5; G_fin は m ≤ 6 の正則集合 n^m v^{m−1} w 全体 | 事前 |
| R2-A2 | `r2_a2_classes.py 10` | C_k の遺伝性、生成関数と列挙の一致、統計 | 04 | 分離順列 n ≤ 10（遺伝性は n ≤ 9） | 事前 |
| R2-E1 | `r2_ud_clusters.py <UD dir>` | 三動詞群の事前固定検定 | PREREG.md（commit 33125bc7 で実行前に固定） | UD 6 treebank（HEAD は PREREG 記載） | **事前固定** |
| R2-E2 | `r2_dryer_models.py <dryerorder/cldf>` | Dryer 再集計、LOFO 対数尤度、語族ブートストラップ | 10 §2 | 576 言語 | **探索的**（データは Round 1 で既見） |

データ: dryerorder @9f6b663（CC-BY-4.0）; UD treebanks（CC BY-SA 3.0/4.0）。いずれも本体は commit せず、集計値と最大 20 件の 213 例（今回 0 件）だけを保存する。


---

<!-- SOURCE FILE: 09_EXPERIMENT_RESULTS.md -->

# 09 — 実験結果（実行したものだけ）

**最終再実行**（2026-12-05 JST、Python 3.13.18）: 全 9 スクリプトを再実行し、`code/out/*.json` 8 ファイルの SHA-256 が再実行前と**完全一致**（`code/out/SHA256SUMS.txt`）。`r2_production_stack.py` は JSON を出力しない（stdout のみ）ので、その数値は再実行の stdout を目視照合した（一致）。

## R2-A1（`r2_a1_cost.py 8 10`）
- 全順列 n ≤ 8: 区間 DP と分解木公式の不一致 0、非分離順列は両者とも ∞/非分離で一致（n=8 で 31,762 個）。n ≤ 7 は全括弧付け総当たりとも不一致 0。
- 分離順列 n ≤ 10（206,098 個 at n=10）: 不一致 0。
- 分布: n=5 {0:42, 1:44, 2:4}; n=6 {0:132, 1:209, 2:52, 3:1}; n=7 {0:429, 1:924, 2:418, 3:35}（Round 1 E5 と一致）; n=8 {0:1430, 1:3927, 2:2695, 3:493, 4:13}; n=9 {0:4862, 1:16303, 2:15333, 3:4715, 4:371, 5:2}; n=10 {0:16796, 1:66691, 2:80619, 3:36301, 4:5519, 5:172}。c(2314) = 1。

## R2-B（`r2_processors.py 7`, `r2_processors_contig.py`, `r2_production_stack.py`）
- M0 の受理集合 = Av(213)（n ≤ 7）。M1, M2a, M2a_len, M2b, M2c, M2d, M2e は全順列を受理（非分離を含む）。全機械で費用 0 の集合 = Av(213)。
- n=7 で p = c となる分離順列数（1806 中）: M1 994, M2a 1239, M2a_len 994, M2b 1284, M2c 1514, M2d 1183, M2e 1476。最小不一致: M1 2314 (c=1,p=2); M2a 3214; M2b 2314; M2c 34215; M2d 3214; M2e 34215。
- p ≥ c が全分離順列で成立: M1, M2a, M2a_len, M2d（n ≤ 7）。M2b, M2c, M2e では p < c が 9 件（n=7）。
- p_{M2a}(2413) = p_{M2a}(3142) = 1。
- 産出スタック: 上→下の計画 = Av(312)、下→上の計画 = Av(132)（n=3..7 で一致）。

## R2-N1（`r2_n1_trees.py 4 4`, `r2_n1_m5_and_fin.py`）
| m | CORE | ALL | HARM | π_V(CORE) | π_V(ALL) | 実装一致 |
|---|---:|---:|---:|---|---|---|
| 1 | 2 | 2 | 2 | Av(213) | Sep | ✓ |
| 2 | 16 | 20 | 12 | Av(213) | Sep | ✓ |
| 3 | 180 | 336 | 72 | Av(213) (5) | Sep (6) | ✓ |
| 4 | 2340 | 6960 | 432 | Av(213) (14) | Sep (22) | ✓ |
| 5 | 32044 | 156176 | — | Av(213) (42) | Sep (90) | 実装 1 のみ |
交差依存語順: CORE と ALL に全 m で含まれ、HARM には m ≥ 2 で含まれない（m ≤ 4）。G_fin（CORE）: 正則集合 n^m v^{m−1} w の中で導出可能なのはちょうど交差対応の 2^m 個（m ≤ 6、余分 0・欠落 0）。

## R2-A2（`r2_a2_classes.py 10`）
- 生成関数の級数と列挙が n ≤ 10 で一致。平均 c / n: 0.116 (n=5), 0.148 (7), 0.175 (10)。最大 c: 2, 3, 5。
- C_0 は遺伝的。C_1, C_2, C_3 は非遺伝的（最小反例は 04）。

## R2-E1（PREREG; `r2_ud_clusters.py`）
10 §1 の表。213 = 0（判定可能な 4 treebank、計 3,571 件）。

## R2-E2（探索的; `r2_dryer_models.py`）
10 §2 の表。576 言語 / 101 語族 / 230 属。LOFO: tier 自由 = wfix+c+非分離 = −1475.0（均一比 +355.5）, Mirror +306.5, exp(wfix) +302.8, Av(213) +259.7, exp(c)+非分離 +255.1, Sep +26.9。ブートストラップ: P(t0>t1)=1.000, P(t1>t2)=1.000, P(t2>t3)=0.215。


---

<!-- SOURCE FILE: 10_EMPIRICAL_PREDICTIONS.md -->

# 10 — 経験的予測・データ・競合モデル

## 1. 事前固定した独立領域: UD の三動詞群（PREREG.md に従う）
PREREG を commit（33125bc7）した後にデータを取得・集計（`code/r2_ud_clusters.py`）。treebank の HEAD は PREREG 記載と一致。

| treebank | N（三動詞群） | 123 | 132 | 213 | 231 | 312 | 321 | 213 の割合 | P1 (≤1%) | P2 f(213) ≤ f(312) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| German-HDT | 2915 | 0 | 406 | **0** | 0 | 1 | 2508 | 0% | 合格 | 合格（0 ≤ 1） |
| German-GSD | 164 | 0 | 26 | **0** | 0 | 0 | 138 | 0% | 合格 | 合格（0 ≤ 0） |
| Dutch-Alpino | 267 | 191 | 10 | **0** | 0 | 66 | 0 | 0% | 合格 | 合格（0 ≤ 66） |
| Dutch-LassySmall | 225 | 119 | 32 | **0** | 0 | 74 | 0 | 0% | 合格 | 合格（0 ≤ 74） |
| Afrikaans-AfriBooms | 5 | 0 | 2 | 0 | 0 | 3 | 0 | — | 判定不能（N<100） | — |
| German-PUD | 0 | — | — | — | — | — | — | — | 判定不能 | — |

- 四動詞群（検定に使わない、件数のみ）: HDT 30, Alpino 16, LassySmall 15, GSD 4。
- **P1 は全ての判定可能な treebank で合格**（213 は 3,571 件中 0）。反証条件（> 2%）には該当しない。
- **しかし識別力は弱い**: tier0 の 231 も全 treebank で 0、ドイツ語では 123 と 312 もほぼ 0、オランダ語では 321 が 0。各言語で 6 順序のうち 3 つ前後が 0 なので、「213 が最も稀」は自明に近い。意味のある対比はオランダ語の **312（66, 74 件）対 213（0 件）** だけで、これは c の予測（c(312)=0 < c(213)=1）と一致するが、SAND で既知のパターンの標準語コーパスでの再現である。
- 競合モデル（PREREG §4 の指標）: c モデルのペア予測 5/5 を全 treebank で満たす（213=0 のため自明）。swap 距離モデルは 11/13（Dutch, German）。swap 距離は German の 132（IPP, 406 件）を距離 2 として低く予測し外れる。

## 2. Dryer 2018 の再分析（**探索的**: このデータは Round 1 で既に見た）
`code/r2_dryer_models.py`。独立に書いたコードで再集計: 576 言語、101 語族（語族欠損は言語単独扱い）、230 属。違反数は Round 1 と一致（Mirror 96/53/30, Av(213) 11/8/6, Sep 5/3/2）。

### 2.1 語族単位の leave-one-family-out（LOFO）予測対数尤度（言語単位、高いほど良い）
パラメータは学習側の語族だけで格子探索。均一分布 = −1830.6。

| モデル | 自由パラメータ | LOFO 対数尤度 | 均一との差 |
|---|---:|---:|---:|
| tier 自由（tier0–3 に別々のロジット） | 3 | −1475.0 | +355.5 |
| wfix + c + 非分離ペナルティ | 3 | −1475.0 | +355.5（tier と同じ分割） |
| Mirror クラス（漏れ ε） | 1 | −1524.1 | +306.5 |
| exp(−β·wfix) | 1 | −1527.8 | +302.8 |
| exp(−β·反転数最小) | 1 | −1562.8 | +267.7 |
| Av(213) クラス | 1 | −1570.9 | +259.7 |
| exp(−β·p_{M2a})（スタック費用） | 1 | −1571.0 | +259.5 |
| exp(−β·c) + 非分離ペナルティ | 2 | −1575.5 | +255.1 |
| Sep クラス | 1 | −1803.7 | +26.9 |

- 単独で最も強いのは**固定階層との同型性（Mirror / wfix）** — 既知の知見（Culbertson らの同型性選好）と整合。
- **c は wfix に上乗せして LOFO で +52.7 の改善**（+302.8 → +355.5）。すなわち「非 mirror の中で 213 を含む分離順序（tier2）は 213 を含まない順序（tier1）より稀」という区別は、語族を外しても予測力を持つ。これが今回の実データで c が持つ唯一の追加説明力である（探索的）。
- Sep を硬い制約として使うモデルは均一分布よりわずかに良いだけ（22/24 を許すため）。

### 2.2 tier の単調性（語族単位ブートストラップ、seed 20261204、2000 回）
| tier | 順序数 | 言語数/順序（観測） | 95% 区間 |
|---|---:|---:|---|
| 0 (Mirror) | 8 | 60.0 | 34.8–91.4 |
| 1 (Av(213)∖Mirror) | 6 | 14.2 | 5.7–24.7 |
| 2 (Sep∖Av(213)) | 8 | 0.75 | 0.12–1.62 |
| 3 (非分離) | 2 | 2.5 | 0.0–7.0 |
- P(t0 > t1) = 1.000, P(t1 > t2) = 1.000, **P(t2 > t3) = 0.215**。LOFO で t0 > t1 > t2 は 101/101 の語族除外で成立。
- **非単調性（tier3 > tier2）は語族再標本化でも消えない**。2413 の 5 言語を削除して単調性を作ることはしない。tier3 の 2.5 は 2413 だけによる（3142 は 0）。

## 3. 予測の状態まとめ
| 予測 | 状態 |
|---|---|
| P1（Av(213) 外の中立語順は Sep 内） | 名詞句: 外の 4 順序中 3 が Sep 内、2413 は係争（07: 1 言語が別構造寄り、4 言語データ不足）。三動詞群: 外の順序（213）が 0 件で検査対象なし。**未決** |
| P2（c が増えると頻度が下がる） | 名詞句で tier1 > tier2 は頑健（探索的）。三動詞群で f(213)=0 ≤ f(312)（事前固定、ただし既知パターン）。**一部支持、ただし独立な新規データでの識別的検証はまだない** |
| P3（213 出現数等が同じで c が異なる対の比較） | データなし。実施していない |
| 非分離の硬い排除（Sep の外側境界） | 頻度データ上は支持されない（tier3 > tier2）。スタック処理費用も 2413 を tier2 と同等に扱う（05）。**最も弱い部分** |

## 4. 反証条件（Round 2 で更新）
- 全称命題「選択連鎖の中立語順は全て Sep」: 真正の反例が一つ確定すれば偽（語族数は問わない）。
- c の段階予測: 事前固定した新しい領域で tier1 ≤ tier2（あるいは c と頻度の無相関）が出れば捨てる。
- 三動詞群での核: 213 が 2% を超える treebank が出れば捨てる（今回は 0%）。


---

<!-- SOURCE FILE: 11_FLAGSHIP_SYNTHESIS.md -->

# 11 — 統合: 表現（T1）・説明（T2）・予測（T3）の接続と成立範囲

## T1 表現（証明済み）
1. **Thm A.3**（Round 1, 再監査済み）: 選択連鎖上の純一階 CCG で、交差合成なし = Av(213,312)、後退交差合成 <B× を除く = Av(213)、前進交差合成を除く = Av(312)、全規則 = Sep。
2. **Thm A1**（Round 2）: 最小 <B× 数 c(π) = 分解木の負節点 v のうち r(v) < n かつ pos(r(v)) < pos(r(v)+1) のものの数。構造（separating tree = 分解木の細分化）は既知。
3. **A2**: c の二変数生成関数（代数的）、C_0 = Av(213) は順列クラスだが C_k (k ≥ 1) は**遺伝的でない**（最小反例 524316 → 24315）。
4. **Thm C**（Round 2, 簡約モデル Σ_m）: 同じ規則系 R_core（後退交差合成のみ除外、次数 ≤ 2）が (i) 任意長の交差依存を正しい述語–項構造で生成し、有限語彙で非文脈自由言語を生成する、(ii) 動詞の語順をちょうど Av(213) に制限する; (iii) <B× を加えると動詞語順はちょうど Sep。木の上でもスラッシュは語順から復元できる（gap-sign の保存）。

## T2 説明（主に否定的）
- Round 1 の Φ_grade（c = 一要素ずつの非 LIFO 取り出し数）は**偽**（最小反例 2314）。
- 独立に定義した 7 つのスタック処理器はどれも c と一致せず、M1 以降はどれも非分離順列を受理する（2413 の費用は c = 1 の順序と同じ 1）。c と一致するのは意味単位の chunk 処理器だけで、その費用定義は <B× の言い換えになる（説明として数えない）。
- 正の部分は「費用 0 の層 = 単一スタックで下から上へ理解する処理器の受理集合 = Av(213)」だけで、これは Knuth/Medeiros の既知の結果の言い換え。
- 2×2 表: 理解（下→上）は Av(213)、上→下の計画からの産出は Av(312) — 類型論の非対称性は**理解側**と一致する。なぜ理解側の制約が可能な語順を決めるのかの独立の根拠は得られていない。
- **結論: T2 は成立しなかった。** <B× が稀である理由を、独立に定義された処理原理から導けていない。

## T3 予測（弱い支持、識別力不足）
- 事前固定の UD 三動詞群検定: 213 は 3,571 件中 0（P1 合格）。ただし 231 も 0 で、既知パターンの再現。
- Dryer（探索的）: c は固定階層同型性（wfix）に上乗せして語族 LOFO で +52.7 の予測改善。t0 > t1 > t2 は語族再標本化で頑健。**t2 < t3（非分離のほうが多い）**は消えない。
- 2413 の五言語: 確定した真正の反例なし、確定した排除もなし（4 言語は資料取得不能）。

## 成立範囲
- 連鎖: 完全（T1）。項を伴う背骨 Σ_m: 簡約モデルで完全（T1）。一般の選択木（同種の複数項、型上昇、素性）: 未検査。
- T1–T3 の接続: T1 ↔ T3 は名詞句・動詞群で整合するが、T2 が欠けているため「なぜ」の説明にはなっていない。

## 依頼書の最終問いへの答え
> この研究は、自然言語で特定の語順が選ばれる理由を新しく説明したのか。それとも既存理論間の数学的対応を明らかにした段階なのか。
**既存理論間の数学的対応を明らかにした段階である。** Steedman（CCG・分離可能性）、Cinque/Abels–Neeleman（左方移動）、Medeiros（単一スタック）の三理論が、選択連鎖上では「後退交差合成の有無」という一つのスイッチの両側に並ぶこと、そしてそのスイッチを切った同じ文法が交差依存（非文脈自由）を生成しつつ動詞語順を Av(213) に制限することを証明した。しかし、なぜそのスイッチが切られているのか（なぜ理解側の下→上 LIFO 制約が語順を決めるのか）は説明していない。

> 両者を分ける残りの唯一の急所は何か。
**「後退交差合成（= 213 型の語順 = 理解時のスタックの非 LIFO アクセス）がなぜ稀なのか」を、CCG にも Medeiros のパーサにも依存しない独立の原理から導き、その原理が既存三理論と異なる予測を出す領域で検証すること。** 今回の結果は、少なくとも素朴なスタック処理費用はこの役割を果たさない（c と一致せず、非分離順列を区別しない）ことを示した。


---

<!-- SOURCE FILE: 12_ADVERSARIAL_AUDIT.md -->

# 12 — 敵対的監査（自己監査。独立査読ではない）

## 数学者の視点
- **A1**: 全導出が分解木の二分細分化で尽くされることは Lemma 2.1 + 2.3 で示した（Lemma 2.3 は既知 — arXiv 1904.04904 Prop. 4.14 と同内容）。r(v) の規約（ラベル順の最大）、d_r の符号、r = n（適用）、n = 1、同符号縮約、二重計上（細分化節点は一つの D-節点にだけ帰属）を本文で扱った。3 実装で n ≤ 10 一致。弱点: 数学的深さは小さい。
- **A2**: 「順列クラス」と呼ぶ前に遺伝性を検査し、k ≥ 1 で偽と判明。生成関数は導出 + n ≤ 10 の一致。漸近（平均 ~ αn）は未証明。
- **N1**: 規則の型スキーマ（調和/交差の定義、混在は交差、次数 ≤ 2）を実行前に固定。2 実装（添字付き原子の生成 / 添字なし原子の CKY + 意味依存照合）が m ≤ 4 で完全一致。一般 m の証明は Lemma N.0（動詞集合は区間、スラッシュは復元可能）に依存し、これは「各範疇が異なる原子を選択する」簡約モデルの性質。**同種の複数項・型上昇・素性のあるモデルでは成り立たない可能性が高い。** 非 CFL の主張は固定有限語彙・固定規則で、正則交差と準同型を通して証明（m ごとに語彙が変わる族ではない）。
- **B1**: 2314 以外の不一致（3214, 34215 など）も記録。online/offline を区別（全て offline 最小）。処理器が命令ラベルを知っている仮定を明示。M3 の一致は言い換えとして除外。

## 統語論者の視点
- Σ_m は Steedman のオランダ語分析の**簡約**で、上位動詞が下位動詞の主語を取る繰り上げ範疇を再現していない。忠実モデルでの N1 は未検査。
- 名詞句の NOD（Dem > Num > A > N の選択連鎖）はカートグラフィー的仮定。形容詞・数詞を付加詞や同格句とみる分析（Teop の文法書自身の分析）では連鎖にならない。
- オランダ語の 1-3-2・3-1-2 は非動詞的な 3 を含むという分析（Barbiers ら）が正しければ、動詞群での Av(213) の支持は分析依存になる。

## 類型論者の視点
- Dryer の 576 言語は独立でない。語族 LOFO と語族ブートストラップで扱ったが、地域（macroarea）の感度分析は行っていない（CLDF の macroarea 欄が空の言語がある）[未実施]。
- Dryer の分析は Round 1 で既見のデータに対する**事後的**なもの。c の追加説明力（+52.7）は探索的結果にすぎない。
- UD 検定は事前固定だが、既知パターンの再現で、6 順序中 3 前後が 0 のため識別力が低い。
- tier の非単調性（tier3 > tier2）を隠していない。2413 を削除して単調性を作っていない。
- 五言語のうち 4 言語は資料取得不能。取得不能は反例の排除ではない。Teop の「別構造」判定は文法書自身の分析によるが、基準の一様適用（対照言語）は未検査。

## 新規性
- 数学的な公式が新しくても（A1, A2）、言語学的に既知の効果（Cinque 型の有標性の段階）しか説明しない。**旗艦とは評価しない。**
- Thm C は「交差依存」と「語順の核」を同じ規則系で結びつけた点で、文献に見当たらない組合せ（[UNVERIFIED]）。ただし簡約モデル限定。

## 撤回・訂正
- Round 1 Φ_grade を撤回（05）。Round 1 の反証基準「2 語族以上」を撤回（07）。
- 誤りが判明した Round 2 の主張はない。全コードを最後に再実行して出力一致を確認（09）。


---

<!-- SOURCE FILE: 13_FINAL_VERDICT.md -->

# 13 — 最終判定（Round 2）

## 判定: **NO-GO（凍結）**
Round 1 の CONDITIONAL GO の三条件に対する結果:
1. 新規性の確認 — 部分的。規則部分集合 ↔ Av(213) の対応、Thm C は確認した範囲の文献に明示なし（[UNVERIFIED]）。A1 の構造は既知。
2. N1 — **成功**（簡約モデル Σ_m で N1a/b/c を全 m で証明、2 実装で検証、有限語彙で非 CFL）。
3. 独立領域の事前固定検定 — 実施し合格したが、既知パターンの再現で識別力が低い。

それでも NO-GO とする理由（依頼書 §12 の基準）:
- **T2（説明）が成立しなかった。** 独立に定義したスタック処理器は c と一致せず、非分離順列を区別しない。c と一致する処理器は <B× の言い換えになる。<B× / 213 型語順が稀である理由を、既存理論から独立した原理で導けていない。
- **重要な検証が実行不能だった。** 2413 の五言語のうち 4 言語の一次資料を取得できず、Sep の外側境界は支持も反証もできない。頻度データでは非分離（tier3）が tier2 より多く、外側境界は最も弱い。
- 次の一命題で中心的障壁が解消する、と具体的に示せない。残る障壁（独立の説明原理）は単一の数学的命題ではなく、概念的な原理の発見を要する。条件付き GO を繰り返さない。

## 採点（100 点満点、主観的尺度。成功確率ではない）
| 項目 | 配点 | (i) 証明・検証済み | (ii) 次の旗艦成功時 | 根拠 |
|---|---:|---:|---:|---|
| 言語学の根本問題 | 30 | 12 | 21 | 三理論を一つの規則スイッチで並べ、交差依存と語順の核を同じ文法で結んだ。説明は未達 |
| 現象の説明力 | 25 | 9 | 17 | UD 三動詞群で 213 = 0/3571（再現）、Dryer で c が wfix に上乗せ +52.7（探索的）。外側境界は弱い |
| 数学 | 20 | 9 | 13 | Thm A.3, A1, A2, Thm C（N1a/b/c, 非 CFL）。いずれも証明は短い |
| 新規性 | 15 | 8 | 11 | Thm C と規則部分集合対応は見当たらない（未確認）。A1 の構造は既知 |
| 実現可能性 | 10 | 6 | 6 | 一次資料の取得不能、識別的な独立データの欠如、T2 の入口が閉じた |
| **合計** | 100 | **44** | **68** | |
| (iii) 継続妥当性 | | **35** | | |

### Round 1（43 / 74 / 60）からの変化
- (i) 43 → 44: 数学 +2（A1, A2, Thm C）、言語学 +1（Thm C による A–B 接続）、実現可能性 −2（資料取得不能・T2 の主要経路の否定）。
- (ii) 74 → 68: Round 1 の旗艦案は「処理器との一致（Φ_grade/Φ_tree）」に依存していたが、Φ_grade は偽で、独立処理器との一致も否定された。成功時の上限を下げた。
- (iii) 60 → 35: T2 の自然な経路が閉じ、識別的データの入手見込みが低い。

## TCS #1 との比較
| 観点 | TCS #1 | Project #2 Round 1–2 |
|---|---|---|
| 数学の一般性 | 固定有限半群型付けの下での CFL 分布学習の一般定理群 | 選択連鎖・簡約背骨モデル上の順列クラスの対応 |
| 証明の深さ | 多項式時間再構成、特徴データ量の上下界など、長い証明 | 各定理 1–2 頁の初等的証明 |
| 完成度 | 査読中の完成論文（R1） | 研究ノート段階 |
| 言語学的射程 | 学習可能性理論（間接的） | 語順普遍性の論争に直接触れる（ただし説明は未達） |
| 既存理論との独立性 | 独自の枠組み | Steedman・Cinque・Medeiros の理論の間の対応であり、独立の説明ではない |
**TCS #1 と同等以上の価値を示す道筋は、今回の結果からは示せない。**

## 一番価値がある結果
**Theorem C（06）**: 後退交差合成だけを除いた同一の CCG 規則系が、(i) 任意長の交差依存を正しい述語–項構造で生成し（有限語彙で非文脈自由言語）、(ii) 選択背骨の動詞の語順をちょうど Av(213)（= Cinque の U20 の 14 順序の一般化、= オランダ語三動詞群の 2-1-3 の不在）に制限し、(iii) 後退交差合成を加えると動詞語順はちょうど分離可能順列になる。
価値: 「人間言語は文脈自由を超える（弱文脈依存性）」という計算能力の事実と、「特定の語順は現れない」という類型論の事実が、**同じ一つの形式系の中で両立し、しかも一つの規則の有無で切り替わる**ことを、簡約モデルながら証明した点。両者は通常別々の文献で扱われる。限界: 簡約モデル（繰り上げ範疇・同種の複数項・型上昇なし）でしか証明していない。

## 保存
得られた定理は保存した（本フォルダ）。依頼書の指示に従い、短報の作成には勝手に移らない。


---

<!-- SOURCE FILE: 14_NEXT_PROMPT.md -->

# 14 — 凍結理由と再開条件（NO-GO のため次ラウンド依頼書は作らない）

## 凍結理由
1. **説明層（T2）の欠如**: <B×（213 型語順）が稀である理由を、CCG にも Medeiros のパーサにも依存しない独立原理から導けなかった。素朴なスタック処理費用は c と一致せず、非分離順列を区別しない（05）。
2. **検証の実行不能**: Dryer の 2413 の五言語のうち 4 言語の一次資料を取得できなかった（07）。分離可能性の外側境界は未決。
3. **識別的な独立データの欠如**: 取得できた独立領域（UD の三動詞群, n=3）は既知パターンの再現にとどまり、Av(213) と競合仮説を識別しない（10）。n ≥ 4 の自由な選択連鎖の語順データは入手できていない。

## 保存された成果（再利用可）
Thm A.3（Round 1）, Thm A1, A2（生成関数・非遺伝性）, Thm C / N1a–c（簡約背骨モデル）, Φ_grade の反例, 処理器の否定的結果, UD 事前固定検定, Dryer の LOFO 再分析。

## 再開条件（いずれか一つを満たしたときに再検討）
- **R1（データ）**: n ≥ 4 の選択連鎖について、言語間または言語内で Av(213)∖Mirror・Sep∖Av(213)・非分離の各層の順序が十分な種類・件数で観測できるデータ（例: 意味作用域で順序付けた接辞連鎖の類型論データベース）が入手可能になる。
- **R2（説明原理）**: 「なぜ理解側（下→上の解釈）の制約が可能な語順を決め、産出側（上→下の計画）の制約は決めないのか」について、既存三理論と異なる予測を出す独立の原理（学習・伝達・記憶のいずれか）が具体的に定式化される。
- **R3（反例の解決）**: Yapese（Jensen 1977, 公開版あり・今回はブラウザ検査で取得不能）、Kilivila（Senft 1986）、Katu（Costello 1969）、Drehu（Tryon 1967/68）の該当頁を著者が入手し、Research-Library に保存する。一つでも真正の反例が確定すれば、分離可能性の全称命題は偽になり、核 Av(213) と周縁の二層理論の再設計が必要。
- **R4（形式）**: 忠実な繰り上げ範疇・同種の複数項をもつ選択木で Thm C が成立するかを、著者が短い独立課題として扱う判断をした場合（これ自体は旗艦ではない）。


---

<!-- SOURCE FILE: code/README.md -->

# code/ — Round 2 "One Rule Apart"

Python 3 (tested 3.13.18), standard library only. Run from `round2-one-rule-apart/`. Deterministic except the
family bootstrap in `r2_dryer_models.py` (seed 20261204). Output checksums: `out/SHA256SUMS.txt` (verified identical
after a full re-run on 2026-12-05).

| Script | Command | Output | What |
|---|---|---|---|
| r2_a1_cost.py | `python3 code/r2_a1_cost.py 8 10` | out/r2_a1_cost.json | c(π): interval DP / decomposition-tree formula / brute force; all perms n≤8, separable n≤10 |
| r2_processors.py | `python3 code/r2_processors.py 7` | out/r2_processors.json | stack machines M0, M1, M2a, M2a_len, M2b, M2c vs c, all perms n≤7 |
| r2_processors_contig.py | `python3 code/r2_processors_contig.py` | out/r2_processors_contig.json | M2d, M2e (input-contiguous blocks) — added after r2_processors |
| r2_production_stack.py | `python3 code/r2_production_stack.py` | stdout | stack-producible orders (top-down / bottom-up planning) |
| r2_n1_trees.py | `python3 code/r2_n1_trees.py 4 4` | out/r2_n1_trees.json | selection spine Σ_m: generation (indexed atoms) and CKY + semantic check (unindexed atoms) |
| r2_n1_m5_and_fin.py | `python3 code/r2_n1_m5_and_fin.py` | out/r2_n1_m5_and_fin.json | m=5 (generation only); finite lexicon G_fin cross-serial check m≤6 |
| r2_a2_classes.py | `python3 code/r2_a2_classes.py 10` | out/r2_a2_classes.json | generating function vs enumeration, hereditary test of C_k |
| r2_ud_clusters.py | `python3 -I code/r2_ud_clusters.py <dir with UD_* clones>` | out/r2_ud_clusters.json | PREREG three-verb-cluster test |
| r2_dryer_models.py | `python3 -I code/r2_dryer_models.py <dryerorder/cldf>` | out/r2_dryer_models.json | Dryer recount, LOFO log scores, family bootstrap (exploratory) |

## Data (not redistributed; only aggregates stored)
- Dryer 2018: `git clone https://github.com/cldf-datasets/dryerorder && git -C dryerorder checkout 9f6b663745555e343239935543387c9f81328890` (CC-BY-4.0).
- UD treebanks (GitHub UniversalDependencies, shallow clones at): UD_German-GSD f223fbc, UD_German-HDT 8c45e44, UD_German-PUD d9c3dfb,
  UD_Dutch-Alpino cc9c460, UD_Dutch-LassySmall 75b44e6, UD_Afrikaans-AfriBooms ba0bd43 (CC BY-SA 4.0; PUD CC BY-SA 3.0).
