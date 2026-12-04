# PROJECT2_POS_TRANSFER_FULL — 構文横断的な知識移送と刺激の貧困（Round 2）

*2026-12-04。ラベル：[KNOWN] [COROLLARY] [PROVED IN THIS RUN] [CONDITIONAL] [CONJECTURE] [COUNTEREXAMPLE] [EXPERIMENT ONLY] [FAILED ROUTE]。点検は同一セッションの自己点検であり、独立査読ではない。*

## 最終の問いへの答え（要約）

> 個々の構文では直接証拠が不足していても、別の構文の経験を通じて、その構文に必要な構造的汎化を獲得できるのか。

英語の助動詞前置を写した文法族 𝔉（主語・目的語関係節（中央埋め込み）、補文、文の等位接続）で、**答えは三つに分かれる**。

1. **範疇の中身は、別の構文の経験で決まる**。ただし条件が二つある。一つは、分布的証拠を**全文脈の ∀ 合成**（概念閉包）で使うこと。もう一つは、名詞句が**文頭（主語）と文末（目的語）の両方**に現れる文脈、または両側に語がある位置の文脈を含むこと（定理 A、命題 I）。片方の端だけでは、補文の外装（the boy can say that the girl）か等位の外装（the girl and the dog can swim）が必ず範疇に入り込み、それぞれ固有の誤った疑問文を生む。
2. **共有そのものは、経験では確かめられない**。疑問文の主語が平叙文の名詞句と同じ範疇であること（B3）は、どこかの構文に複雑主語が現れるまで、データからは検証できない（命題 T2a。前回の定理 C と同型の二点法）。目的語からの移送が速いのは、このバイアスのおかげである。
3. **規則が範疇を参照すること（B1）も、経験では選べない**（命題 L）。線形規則とは区別できない。

したがって、なお事前に必要なのは次の三つ。B1（規則は範疇を参照する）、B2（範疇は ∀ 合成で作る。代入可能性型の ∃ 合成は、構文を足すほど悪化する。命題 P）、B3（位置間で範疇を共有する）。他方、名詞句範疇の**中身**（補文・等位の外装を除いた、任意の深さの NP）は、補助構文の分布から計算される。

## 最有力の結果（英語の定理文）

**Theorem A.** Let 𝔉 be the grammar U → S | S and U; S → NP Aux VP; NP → the N | NP RC; RC → who Aux VP | who NP Aux Vt; VP → Vi | Vt NP | Vc that S, with disjoint lexical classes. Let L = L(U), X = L(NP), Y₀ = {the N}, and for a set C of contexts let C† = {u : l u r ∈ L for all (l, r) ∈ C}. Then:
(A1) X ⊆ C† for every set C of contexts shared by all of Y₀;
(A2) {c_I, c_F}† = X for every sentence-initial context c_I shared by Y₀ and c_F = (the N₀ Aux Vt, ε);
(A3) for every set C of sentence-initial contexts shared by Y₀, C† contains the N₁ Aux Vc that the N₂ ∉ X;
(A4) for every set C of sentence-final contexts shared by Y₀, C† contains the N₂ and the N₁ Aux Vi ∉ X.
Consequently X is characterized by two contexts of different shapes but by no set of contexts of a single shape. For the category-referring question rule Q[C†] = Aux·C†·L(VP): if C consists of sentence-initial contexts only, or of sentence-final contexts only, Q[C†] contains strings outside L(Aux NP VP); if C ⊇ {c_I, c_F}, Q[C†] = L(Aux NP VP), i.e. main-auxiliary fronting at every depth, including centre-embedded subjects. (That any one initial and any one final context suffice is Conjecture A2′, verified for all 68 pairs up to length 16.)

## 次に証明すべき唯一の命題

P★★（端の定理）：補文の外装をもつ文法では文頭だけ、等位の外装をもつ文法では文末だけの文脈集合は、錨のある範疇を特徴付けない。一方、φ による分離の仮定のもとでは、任意の文頭文脈 1 つと任意の文末文脈 1 つで特徴付けられる。詳細は付録 09 §6。

## 保存・再現

- **GitHub への push：できていない**（今回も `add_repo(push)` が拒否された）。ローカルブランチ `project2/poverty-of-stimulus-research` に commit（基点 `04b687c`、前回の末尾 `7227e92`、今回 `cb5ef94`、`0998da8`、最終 SHA は会話の報告に記載）。
- 回収用の成果物：`project2-pos-transfer.bundle`（`main..` の全履歴、前提 ref `04b687c`）、`project2-pos-transfer.zip`（round2-transfer ディレクトリ）、Project「TCS」の `claude/project2-pos/PROJECT2_POS_TRANSFER_FULL.md`。
- 再現：付録 code/README。

---

# 付録（個別記録 00–09）

---

<!-- appendix: 00_PROGRESS.md -->
## 00 PROGRESS — Round 2：構文横断的な知識移送（cross-construction transfer）

### 状態（2026-12-04 16:40 JST 開始）

| 項目 | 値 |
|---|---|
| 基点 | `main` = `04b687c`（リモートで確認、変化なし） |
| 前回の到達点 | ローカルブランチ `project2/poverty-of-stimulus-research` の HEAD `7227e92`（このコンテナに前回の作業ツリーがそのまま残っていた） |
| bundle | `/home/claude/out/project2-pos-research.bundle`：`git bundle verify` 成功（必要な ref は `04b687c`）、`list-heads` = `7227e92 refs/heads/project2/poverty-of-stimulus-research` |
| リモートの同名ブランチ | 無し（`git ls-remote` で確認） |
| push 権限 | **今回も拒否**（`add_repo(push)` が権限分類器で拒否）。再試行しない。ローカル commit、bundle・ZIP、Project 保存に切り替え |
| 保存先 | `research/project2-poverty-of-stimulus/round2-transfer/`（前回のファイルは保持） |

### 方針（著者の決定を反映）

- 前回の H/L/C＋Beta モデルは旗艦にしない。障壁（命題 N、定理 C、命題 R、定理 E）は基準結果として残すが、正しさ・新規性は未監査として扱う。
- 今回の中心：構文（位置）をまたぐ分布的証拠の合成で、目標構文（極性疑問文）の構造的一般化が決まるか。
- CHILDES・人間実験は行わない。合成データと計算検証のみ。

### 到達点（随時更新）

- [x] 主モデル（文脈の形による閉包、`02_MODELS.md`）
- [x] 反例・不可能性（`03_IMPOSSIBILITY.md`）：命題 T2a（共有の検証不能性）、W（局所窓の近道の排除）、L（規則形式は学習されない）、P・C（負の転移）
- [x] T1 定理（`04_TRANSFER_THEOREMS.md`）：定理 A（文頭 1 文脈＋文末 1 文脈で NP がちょうど決まり、片方の端だけでは決まらない）
- [x] T2/T3（`05_SAMPLE_COMPLEXITY.md`）：識別不能 対 定数（MQ）、率の比（正例のみ）、指数分離は失敗ルート
- [x] 実験（`06_EXPERIMENTS.md`, `code/`）
- [x] 橋渡し・監査・判定（07–09）：判定は条件付き GO、採点 52 / 63 / 56

### 次の最小命題

`09_FINAL_DECISION.md` §6 の P★★（端の定理）。第一手は 𝔉 に that 関係節・前置詞句・主要部後置の鏡像を加えた三変種での Exp1・Exp3 の再実行。

### commit 記録（ローカルのみ、リモート未 push）

| 内容 | SHA |
|---|---|
| （開始時）前回 HEAD | 7227e92 |
| 進捗ファイル、文法 F、Exp1–3 | cb5ef94 |
| 定理 A、不可能性、T2/T3、実験・文献・橋渡し | 0998da8 |
| 監査・判定・統合版 | 会話の報告に記載 |


---

<!-- appendix: 01_PRIOR_ART_AND_POS.md -->
## 01 一次文献と前回モデルの限界

検索日 2026-12-04。**読めた範囲**を明記する。要旨のみの確認を精読と呼ばない。

### 1. 今回新たに確認した文献

| 文献 | 読めた範囲 | 使った内容 |
|---|---|---|
| Yoshinaka, R. (2015). General perspective on distributionally learnable classes. *Proc. MoL 14*, 87–98. ACL Anthology W15-2308 | PDF 本文（取得ツール経由の要約。定義・定理番号・ページを確認） | 概念束の定義 S‡, C†（p.89）、代入可能性（Def. 1, p.91）、k-FKP（Def. 2, p.93）、k-FCP（Def. 4, p.95）、Thm 1（代入可能言語は正例から同定可能、p.91）、Thm 4（k-FCP 文法は正例＋MQ で同定可能、p.95）、文脈だけを制限する場合の Def. 7 / Assumption 6（p.96） |
| Diessel, H. & Tomasello, M. (2000/2001). The development of relative clauses in spontaneous child speech. *Cognitive Linguistics* 11(1–2), 131–151. doi:10.1515/cogl.2001.006 | abstract・関連論文中の要約 | 最初期の関係節は提示構文（that's the X that …）に現れる |
| Diessel, H. & Tomasello, M. (2005). A new look at the acquisition of relative clauses. *Language* 81(4), 882–906 | 本文の一部（取得した断片） | 子どもの初期の関係節は孤立した主要部名詞か、より頻繁にはコピュラ文の述語名詞に付く。年長になると主節目的語に付く |
| Baxter, J. (2000). A model of inductive bias learning. *JAIR* 12, 149–198. doi:10.1613/jair.731 | abstract・序論 | 学習者が関連課題の「環境」に置かれる仮定のもとで、多課題からバイアスを学ぶ PAC 型モデル |
| Clark & Eyraud 2007、Perfors et al. 2011、Legate & Yang 2002、Berwick et al. 2011 | 前回の記録（Round 1 `01`）を継承 | — |

**未取得・未精読**：Clark & Lappin 2011（書籍）、Crain & Nakayama 1987 本文、Huddleston の NICE 性質、構文ネットワーク・統語ブートストラッピングの個別研究、Kanazawa–Yoshinaka の分布学習の個別論文、潜在変数の多視点同定（Kruskal、anchored PCFG）の本文。結論はこれらに依存しないよう限定した。

### 2. 前回モデルの限界（監査）

`02_MODELS.md` §1 を参照。要点：G1 は有限状態の近道で解ける。命題 N はそのモデル固有。今回は 𝔉 で近道（局所窓）を証明つきで排除し、補助位置の観測が範疇について情報を持つモデルに移った。

### 3. 最も近い既存定理との比較（四列）

| 既存結果 | 仮定 | 結論 | 証明 | 今回との差と言語学的含意 |
|---|---|---|---|---|
| Clark & Eyraud 2007（代入可能 CFL の正例同定） | 代入可能性：一つの文脈を共有すれば合同 | 多項式同定 | 代入グラフの合同閉包 | 𝔉 は代入可能でない（e と "the N" は (ε, can swim) を共有するが合同でない）。∃ 合成は構文を足すほど悪化する（命題 P）。英語の補文と等位接続が、代入可能性の失敗を助動詞前置の文脈で具体的に引き起こす |
| Yoshinaka 2015 Thm 4（k-FCP は正例＋MQ で同定可能） | 各非終端記号に ≤ k 個の特徴付け文脈 | 極限同定 | 一般の概念束 | 定理 A は 𝔉 の NP が「二つの形から 2 文脈」の FCP をもち、「一つの形に制限すると FCP をもたない」ことを示す。文脈の形＝構文中の位置という言語学的解釈を与え、Def. 7（文脈の制限）のもとで学習が崩れる具体例になる。**技術的には既存の外装組みの特殊例** |
| Clark 2013（概念束・強学習） | 代入可能性の拡張 | 構造の同定 | 概念の閉包 | 閉包の計算自体は同じ。新しいのは「どの構文の文脈で閉包を取るか」の必要十分条件（𝔉 で） |
| Baxter 2000（帰納バイアス学習） | 関連課題の環境から課題が抽出される | 多課題でバイアスを学ぶとサンプル数が減る | 経験過程 | 命題 T2a は、目標課題の診断領域が訓練分布の台の外にあるとき、共有そのもの（環境の仮定）がデータで検証されないことを示す。Baxter の「環境」仮定が POS ではまさに検証不能なバイアス B3 に当たる |
| Perfors et al. 2011（ベイズ的文法比較） | 文法の事前分布と型単位の尤度 | 階層文法が選ばれる | 事後確率の数値比較 | 今回はどの分布的証拠がどの誤りを防ぐかを特定（補文の外装、等位の外装）。ベイズ比較の数値ではなく、閉包の等式で示す |

**判定**：定理 A の技術は既存の概念束（Yoshinaka 2015、Clark）の特殊化である。新しいと言える可能性があるのは、(i) 位置の形による FCP の分解と、補文・等位という自然な外装による障害の特定、(ii) ∀ 合成と ∃ 合成で構文追加の効果が逆になること、(iii) 共有の検証不能性（T2a）との組合せで、移送が「範疇の中身」を決めても「共有」を決めないという分解。いずれも先行研究の網羅的確認は未了。


---

<!-- appendix: 02_MODELS.md -->
## 02 モデルの比較と主モデル

### 1. 前回モデルの監査（必須修正への対応）

| 指摘 | 今回の対応 |
|---|---|
| G1 では主節助動詞が「who の直後でない最初の Aux」で決まり、有限状態で書ける | 新しい文法族 𝔉 では、関係節の中央埋め込み・補文・文の等位接続を任意の深さで許す。first・last・「who の直後でない最初」の三規則は 𝔉 でそれぞれ大量に誤る（`06` Exp3）。窓幅 w の局所規則は、どの w でも誤ることを証明した（命題 W）。一般の合理的関数・二方向変換器を排除できるかは**未解決**（主張を限定） |
| H 対 L と H 対 C を分ける | 今回扱うのは「疑問文規則が参照する範疇の中身」。H 対 L は規則形式バイアス B1 として残り（命題 L）、H 対 C は共有の検証不能性（命題 T2a）として残る。どちらも解決済みとしない |
| 命題 N は前回モデルの帰結にすぎない | そのとおり。今回のモデルでは、補助構文（平叙文の各位置）の観測が範疇の中身について情報を持つ。ただし「共有そのもの」については命題 T2a で再び同型の障壁が現れる |
| L 世界に不自然な平叙文を割り当てない | 今回の世界の違いは「範疇がどの文脈の閉包として決まるか」であり、平叙文の分布は**同一の文法 𝔉** から生成する。差は学習者の合成規則（∀ か ∃ か、どの文脈の形を使うか）から生じる |

### 2. 比較した三つのモデル

| モデル | 内容 | 採否 |
|---|---|---|
| M1 共有潜在文法＋部分観測 | 世界 = 文法 G と構文ごとの用法。目標 = 疑問文の主語範疇 | 外装組みとして採用。潜在木は使わず、文字列の文脈だけで閉包を定義する（ラベル置換に自動的に不変） |
| **M2 多構文の分布的閉包（主モデル）** | 構文（位置）ごとの文脈集合の Galois 閉包で範疇を決め、疑問文規則はその範疇を参照する | **採用**。Yoshinaka 2015 の概念束の外装組み（C† と S‡）にそのまま乗る |
| M3 一般バイアス＋多タスク | 共有表現を複数課題で学ぶ（Baxter 2000） | 比較対象のみ。診断領域が訓練分布の台の外にある点で、多タスクの平均誤差保証は直接使えない |

### 3. 主モデル M2 の定義（English）

**Grammar family 𝔉.**
```
U  → S | S and U
S  → NP Aux VP
NP → the N | NP RC
RC → who Aux VP | who NP Aux Vt
VP → Vi | Vt NP | Vc that S
```
with pairwise disjoint lexical classes N, Aux, Vi, Vt, Vc and the function words the, who, that, and. Variants: **POSS** adds `S → Poss N Aux VP`, `Poss → the N 's`; **LDX** adds `RC → who NP Aux Vc that NP Aux Vt`; **PUT** adds `VP → put NP in NP`. L := L(U), X := L(NP), Y₀ := {the N : N ∈ N}. Target construction: `Q → Aux NP VP`, Q* := L(Q) = Aux·X·L(VP).

**Contexts and closures** (Yoshinaka 2015, §3, notation C†). For C ⊆ Σ*×Σ*, C† := {u : l u r ∈ L for all (l,r) ∈ C}. Ctx(Y₀) := {(l,r) : l y r ∈ L for all y ∈ Y₀}. Shapes: INIT = {(ε,r) : r ≠ ε}, FIN = {(l,ε) : l ≠ ε}, INT = {(l,r) : l, r ≠ ε}.

**Category-referring rule (bias B1).** For Z ⊆ Σ*, Q[Z] := Aux·Z·L(VP).

**Pooling semantics.**
- ∀ (concept) semantics: category estimate = (Ctx(Y₀) ∩ C)† for a chosen family C.
- ∃ (substitution) semantics: u ∼ v iff they share a context in C; category = class of Y₀ under the transitive closure (Clark & Eyraud 2007 style).

**Learning targets.** (i) category identification: estimate = X; (ii) question task: Q[estimate] = Q*.

**用語の注意**：論文 09（*Context versus Kernel Presentations*、旧題 *Frames versus Exemplars*）では frame が文脈の意味で使われている。混同を避けるため、本ラウンドでは「文脈を保ったまま単純名詞句の前後に付く列」を**外装（wrapper）**と呼ぶ（補文の外装 e、等位の外装 k_I, k_F）。

### 4. 学習者が事前に持つもの・経験から得るもの

| 事前（バイアス） | 経験から（補助構文の観測） |
|---|---|
| B1：疑問文規則は分布範疇を参照する（Aux·Z·VP の形）。線形規則を仮説に入れない | 文脈集合 Ctx(Y₀)（単純名詞句の現れる文頭・文末・内部の文脈） |
| B2：範疇は文脈の**∀**合成（Galois 閉包）で決める | 閉包 C† の中身（複雑名詞句がどの文脈に入るか） |
| B3：疑問文の主語範疇は平叙文の名詞句範疇と同じ（共有） | 共有の検証は単純名詞句の範囲でだけ可能（命題 T2a） |
| 文脈の形（文頭・文末・内部）が観測可能であること | どの形の文脈が実際に現れるか |


---

<!-- appendix: 03_IMPOSSIBILITY.md -->
## 03 不可能性・反例（6.3 の反例探索を先行）

依頼書 §6.3 の五種の反例を、すべて同じ世界族 𝔉 とその変種で固定して示す。

### 1. 補助構文を全部知っていても目標が異なる二世界 [PROVED IN THIS RUN]

**Proposition T2a (sharing is unverifiable on its rare part).** Let 𝔉_C be 𝔉 with every subject slot (the NP of S → NP Aux VP, and the NP of RC → who NP Aux Vt) restricted to Y₀, with the same rule probabilities elsewhere, the complex-subject probability being 0. Let ρ be the per-sentence probability, in 𝔉, that a sentence (declarative or question) contains a complex subject. For every learner f deciding whether complex subjects are allowed in questions, after m i.i.d. sentences,
  P_𝔉(f errs) + P_{𝔉_C}(f errs) ≥ (1 − ρ)^m.
Objects, two-sided positions and everything else that does not involve a complex subject have the same law in both worlds.
*Proof.* Round 1, Lemma TV, with the "complex" event = sentence contains a complex subject: conditioned on its absence the two laws coincide, and its probability is ρ in 𝔉 and 0 in 𝔉_C. Then (C2) of Round 1, Theorem C. ∎

**含意**：目的語・述語名詞・両側位置からの移送（命題 I、`05` Exp4 の「両側学習器」）が速いのは、**主語位置と目的語位置が同じ範疇を共有する**という仮定 B3 によるもので、データによるものではない。B3 を確かめるデータは「どこかの構文での複雑主語」だけである。

### 2. 共有範疇を学んでも別の構造操作を選べる二文法 [PROVED IN THIS RUN]

命題 L（`04` §4）：範疇 X が正しく決まっても、線形規則の世界 𝔉_L とは区別できない。B1（規則は範疇を参照する）は学習されない。

### 3. 同じ観測に一致する別の有限状態規則

**Proposition W (no local-window shortcut) [PROVED IN THIS RUN].** For w ≥ 1 and a set W of (w, w)-windows (w tokens left, w tokens right, padded with boundary symbols), let First_W(x) (resp. Last_W(x)) be the first (resp. last) Aux of x whose window lies in W. For no w and no W does First_W (or Last_W) select the main Aux on all of L(S).
*Proof.* Pick x₁ = A a B ∈ L(S) with A ∈ X, B ∈ L(VP), |A|, |B| ≥ w (e.g. A = the N (who a v_i)^w, B = v_t the N (who a v_i)^w); its main Aux is the displayed a, so its window ω must be in W.
First_W: x₂ = the N who a v_c that x₁ a v_i ∈ L(S) (subject = the N + RC → who Aux VP with VP → Vc that S). In x₂ the occurrence of a from x₁ is not the main Aux and precedes the main Aux (the last a). Its window is ω, since |A|, |B| ≥ w. So First_W(x₂) is not the main Aux.
Last_W: x₃ = the N a v_c that x₁ ∈ L(S). The a from x₁ follows the main Aux of x₃ and again has window ω (B is sentence-final in both). So Last_W(x₃) is not the main Aux. ∎

計算機確認（`06` Exp3）：長さ 16 までなら幅 3 の First 規則が存在するが、長さ 20 で幅 5、長さ 24 で幅 6 まで反例が現れる。first Aux, last Aux, 「who の直後でない最初の Aux」は長さ 24 までの 70,386 文でそれぞれ 49,444, 47,008, 38,476 文を誤る。

**範囲の限定**：命題 W は局所窓（strictly local な検査）＋順序選択の族に対するもの。正則先読みつきの合理的関数、二方向変換器（正則関数）が主節助動詞の前置を 𝔉 上で計算できるかは**未解決**。前置の判定は「接頭辞が L(NP) に属し接尾辞が L(VP) に属する」ことで、L(NP) は中央埋め込みにより正則でないが、それだけでは合理的関数の不可能性は従わない（約束問題）。[未解決補題 U1]

### 4. 負の転移

- 命題 P(iii)（`04`）：∃ 合成の学習器は、構文を加えるほど誤った併合が増える。
- 命題 C（`04`）：重さに敏感な構文（所有格 's）を ∀ 合成に加えると、複雑名詞句が範疇から落ち、複雑主語の疑問文を一切作らなくなる（制限 C 型）。

### 5. 証拠の組合せの最小性

定理 A (A3)(A4)：文末の位置を全部取り除くと（文頭の文脈だけ）補文の外装 e が残り、文頭を取り除くと（文末だけ）等位の外装 k_F が残る。どちらの補助位置も単独では不可欠でないが、少なくとも一方の端ずつ、または両側位置（命題 I）が必要。

### 6. 依頼書 §4 の四条件の比較（𝔉 での結論）

| 条件 | 結論 | 根拠 |
|---|---|---|
| 1. 目標構文のみ、直接例なし | 複雑主語へ一般化しない（閉包 = 単純名詞句のみ）。学習器非依存にも識別不能 | `06` Exp1「target-only」；命題 T2a・L |
| 2. 目標＋補助、共有あり（∀ 合成、二つの端） | 範疇が X に一致し、疑問文は Q*（全深さで H） | 定理 A |
| 3. 共有の仮定を外す | 独立化（𝔉_C）では誤り、∃ 合成では過剰生成、不完全な構文の混入では一般化消失 | 命題 T2a・P・C |
| 4. oracle（X を与える） | Q* | 定義 |


---

<!-- appendix: 04_TRANSFER_THEOREMS.md -->
## 04 T1：構文横断的移送の定理（主結果）

### 0. 結論

文法族 𝔉 で、名詞句範疇 X は
- **文頭の文脈だけ**からは（何個集めても）決まらない。補文の外装 "the N can say that the N′" と等位の外装 "the N can swim and the N′" が必ず紛れ込む。
- **文末の文脈だけ**からも決まらない。等位の外装 "the N′ and the N can swim" が必ず紛れ込む。
- **文頭の文脈 1 つと文末の文脈 1 つ**で、ちょうど X に決まる（∀ 合成のとき）。
- 決まった X を参照する疑問文規則は、任意の深さの複雑主語（中央埋め込みを含む）で主節助動詞の前置（H）を与える。

つまり「二つの補助位置はそれぞれ単独では不足、合わせて十分」という明示的な無限族である。ただしこれは、規則形式 B1、∀ 合成 B2、共有 B3 という**バイアスを特定した結果**であり、それらを経験から導いたものではない（`03`, `05`）。

### 1. 補題 [PROVED IN THIS RUN]

**Lemma 1 (anchoring).** In every derivation of every w ∈ L(𝔉), every occurrence of a factor "the N" (N ∈ N) is the yield of a node expanded by NP → the N.
*Proof.* The terminal "the" is introduced only by NP → the N, whose second daughter yields the next terminal. ∎

**Corollary 1 (completeness).** For every C ⊆ Ctx(Y₀), X ⊆ C†.
*Proof.* Let (l,r) ∈ C, y ∈ Y₀, u ∈ X. Since l y r ∈ L, take a derivation; by Lemma 1 the occurrence of y is an NP node. Replacing its subtree by a derivation of u from NP yields a derivation of l u r. ∎

**Lemma 2 (balance).** Let φ(w) = #Aux(w) − #who(w) − #that(w). Then φ ≡ 0 on L(NP), L(RC), L(VP); φ ≡ 1 on L(S); and no string of L(NP) ∪ L(RC) ∪ L(VP) ∪ L(S) contains "and". Hence every w ∈ L(U) factors uniquely as s₁ and s₂ … and s_k with each s_i ∈ L(S), the factors being the maximal and-free factors.
*Proof.* Simultaneous induction on derivations: NP → the N: 0; NP → NP RC: 0 + 0; RC → who Aux VP: −1 + 1 + 0; RC → who NP Aux Vt: −1 + 0 + 1; VP → Vi: 0; VP → Vt NP: 0; VP → Vc that S: −1 + 1; S → NP Aux VP: 0 + 1 + 0. "and" occurs only in U → S and U. ∎

**Lemma 3 (third token).** Every u ∈ X with |u| > 2 has "who" as its third token.
*Proof.* By left recursion u = the N RC₁ … RC_j with j ≥ 1, and every RC begins with "who". ∎

**Lemma 4 (canonical final context).** For l₀ = the N₀ a v with a ∈ Aux, v ∈ Vt: {u : l₀ u ∈ L} = X ∪ X·and·L.
*Proof.* (⊇) l₀ x ∈ L(S) for x ∈ X, and S and U ∈ L(U). (⊆) Let l₀ u ∈ L and let s₁ be its first factor (Lemma 2), s₁ ∈ L(S), s₁ = NP′ Aux′ VP′. NP′ is a prefix of s₁ in X; s₁'s third token is a ∈ Aux, so by Lemma 3 NP′ = the N₀; then Aux′ = a, and VP′ begins with v ∈ Vt, so VP′ = v x with x ∈ X (lexical classes are disjoint). Thus s₁ = l₀ x and u = x or u = x and w with w ∈ L. ∎

**Lemma 5 (initial contexts exclude coordination strings).** For every r and every u ∈ X·and·Σ*, u r ∉ L.
*Proof.* The first and-free factor of u r would be the X-string before the first "and", but φ = 0 on X and φ = 1 on L(S) (Lemma 2). ∎

### 2. 定理 A [PROVED IN THIS RUN]

**Theorem A (two edges are necessary and sufficient in 𝔉).** Let a ∈ Aux, v_i ∈ Vi, v_t ∈ Vt, v_c ∈ Vc, N₀, N₁, N₂ ∈ N.

(A1) For every C ⊆ Ctx(Y₀): X ⊆ C†.

(A2) For every c_I ∈ Ctx(Y₀) ∩ INIT and c_F = (the N₀ a v_t, ε): {c_I, c_F}† = X.

(A3) For every C ⊆ Ctx(Y₀) ∩ INIT: the strings e = the N₁ a v_c that the N₂ and k_I = the N₁ a v_i and the N₂ lie in C† \ X.

(A4) For every C ⊆ Ctx(Y₀) ∩ FIN: the string k_F = the N₂ and the N₁ a v_i lies in C† \ X.

(A5) Consequently X has a characterizing set of two contexts drawn from two shapes, but no characterizing set (of any size, finite or infinite) drawn from INIT alone or from FIN alone. In the terminology of Yoshinaka (2015, Def. 4), the nonterminal NP has a 2-context, while under a restriction of contexts to a single shape it has no k-context for any k.

(A6) For the category-referring question rule: if C ⊆ INIT then a·e·v_i ∈ Q[C†] \ Q*; if C ⊆ FIN then a·k_F·v_i ∈ Q[C†] \ Q*; if C ⊇ {c_I, c_F} then Q[C†] = Q*, which contains a·x·p for every x ∈ X (all depths of subject and object relatives, including centre embedding) and p ∈ L(VP).

*Proof.* (A1) is Corollary 1. (A2) c_F ∈ Ctx(Y₀) since l₀ y ∈ L(S). By Lemma 4, {c_F}† = X ∪ X·and·L, and by Lemma 5 no element of X·and·L lies in {c_I}†; with (A1) this gives {c_I, c_F}† = X.
(A3) Let (ε, r) ∈ C. Then the N₂ r ∈ L, so by Lemma 2 the N₂ r = s₁ and … and s_k with s₁ ∈ L(S) beginning with the N₂. Then e r = (the N₁ a v_c that s₁) and s₂ … and s_k, whose first factor is in L(S) via S → NP Aux VP and VP → Vc that S; so e r ∈ L. Likewise k_I r = (the N₁ a v_i) and s₁ and … and s_k ∈ L. Neither e nor k_I is in X by Lemma 3 (third token a).
(A4) Let (l, ε) ∈ C. Then l the N₂ ∈ L, and appending " and the N₁ a v_i" to a string of L gives a string of L (one more factor). So l k_F ∈ L. k_F ∉ X since X has no "and".
(A5) Immediate from (A2)–(A4).
(A6) The strings a e v_i and a k_F v_i are not in Q* = Aux·X·L(VP): after the fronted Aux, the only X-prefix is the N₁ (resp. the N₂) by Lemma 3, and the next token (a, resp. "and") cannot begin a VP. The last statement follows from (A2). ∎

計算機による確認：長さ 16 まで、文脈の長さ 8 までの全列挙で (A1)–(A4) と一致。さらに **任意の**文頭文脈 × 文末文脈の組 68 通りすべてで {c, c′}† = X（`06` Exp1, Exp3a）。

**Conjecture A2′.** For every c_I ∈ Ctx(Y₀) ∩ INIT and every c_F ∈ Ctx(Y₀) ∩ FIN, {c_I, c_F}† = X. [CONJECTURE；長さ 16 まで全数で確認。一般の文末文脈について「右周辺の NP 位置は NP しか受け付けない」ことの証明が残る]

### 3. 変種の結果

**Proposition P (pooling semantics) [PROVED IN THIS RUN].** (i) (C₁ ∪ C₂)† = C₁† ∩ C₂†: under ∀ semantics, pooling constructions can only shrink the category. (ii) Under ∃ semantics the class of y with respect to C₁ ∪ C₂ contains its classes with respect to C₁ and to C₂. (iii) In 𝔉, under ∃ semantics with INIT ∪ FIN, the class of the N contains both e and k_F (e shares (ε, a v_i) with the N₂-strings; k_F shares (the N₀ a v_t, ε)). So **a substitution learner gets strictly worse as constructions are added, a concept learner strictly better**.
*Proof.* (i) is the definition of C†. (ii) is monotonicity of transitive closure under adding edges. (iii) e·a v_i = the N₁ a v_c that the N₂ a v_i ∈ L and the N₂ a v_i ∈ L; the N₀ a v_t k_F ∈ L and the N₀ a v_t the N₂ ∈ L. ∎

有限標本での確認（`06` Exp2、3 seed 合計、m = 3000）：∃ 学習器は文頭＋文末で E = 12, K = 72、全文脈で E = 12, K = 72, OTHER = 44。∀ 学習器（観測のみ・MQ つき）は文頭＋文末で非 NP の受理 0。

**Proposition C (negative transfer by an incomplete construction) [PROVED IN THIS RUN].** In 𝔉 + POSS, c_P = (ε, 's N a v_i) ∈ Ctx(Y₀) and no u ∈ X with |u| > 2 satisfies u·'s N a v_i ∈ L. Hence for every C ∋ c_P, C† ∩ X = Y₀ and Q[C†] contains no complex subject at all.
*Proof.* "'s" is introduced only by Poss → the N 's, which must occupy the first three tokens of an S; for |u| > 2 the token "'s" is not in third position. ∎
（Lemma 1 はここで破れる：Poss 内の "the N" は NP 節点ではない。）

**Proposition X (safety depends on extraction) [EXPERIMENT ONLY + sketch].** In core 𝔉, the closure over the subject-of-object-relative contexts (l ending in who, r beginning with Aux Vt) equals X on the enumerated range; in 𝔉 + LDX it contains e. *Sketch:* with LDX, "the N₀ who · e · a v_t …" matches RC → who NP Aux Vc that NP Aux Vt.

**Proposition I (a single two-sided position suffices) [EXPERIMENT ONLY].** In 𝔉 + PUT, the closure over the four contexts (… put, in …) of Y₀ equals X on the enumerated range, while INIT and FIN still overgeneralize.

### 4. 規則形式と線形規則

**Proposition L (B1 is not learned) [PROVED IN THIS RUN].** Let 𝔉_L be the world with the same declarative language and usage as 𝔉 whose questions are formed by fronting the first Aux. On simple-subject questions τ_H = τ_L, and the auxiliary (declarative) data are identically distributed, so the data of Theorem A cannot distinguish 𝔉 from 𝔉_L; any learner that produces Q* in 𝔉 produces wrong questions in 𝔉_L (Round 1, Theorem C, with ρ = rate of complex-subject questions).
*Proof.* Round 1 Lemma TV applies verbatim: complex-subject questions are the only observations whose laws differ, and their H-forms and L-forms are disjoint. ∎

### 5. 定理 A が言っていること・いないこと

- 言っていること：B1–B3 を仮定すれば、目標構文（疑問文）の直接例が一切なくても、平叙文の**二つの端**（文頭・文末）の分布的証拠の ∀ 合成から、構造依存の一般化が任意の深さで正しく決まる。どちらか一方の端だけでは、それぞれ固有の誤り（補文の外装の E 型、等位の外装の K 型）が必ず出る。
- 言っていないこと：B1–B3 が経験から獲得されること。共有 B3 は複雑主語が現れるまで検証不能（`05` 命題 T2a）。


---

<!-- appendix: 05_SAMPLE_COMPLEXITY.md -->
## 05 T2・T3：データ量と必要なバイアス

### 1. T2 の結論

- **直接例がゼロの場合**：目標構文のみでは識別不能（命題 L、T2a）。B1–B3 のもとで補助位置を加えると、2 個の文脈（単純名詞句が文頭と文末に現れる文、極めて頻繁）とメンバーシップ質問で X が同定される（定理 A (A2)、Yoshinaka 2015 Thm 4 の設定）。これは「識別不能 対 定数個のデータ」という分離だが、MQ の中身（複雑な平叙文の文法性判断）が学習者に与えられている前提に依存する。
- **正例のみ・健全な学習器**：∀ 合成を観測だけで行う学習器は、複雑名詞句を**文頭（主語）と文末の両方で観測**するまで複雑主語へ一般化しない。待ち時間は約 1/ρ_init（平叙文で主語が複雑な率）。直接例（複雑主語の疑問文）の待ち時間 1/ρ_dir との比は定数（平叙文と疑問文の比）で、**指数的分離は得られない**。
- **両側位置**（put NP in NP の目的語）を使う学習器は 1/ρ_two で済み、主語の稀さを回避する。ただしその速さは共有バイアス B3 によるもので、命題 T2a により世界 𝔉_C では誤る。

### 2. 命題 [PROVED IN THIS RUN（学習器の定義からの直接の帰結）]

**Proposition T2b (attestation learner).** Let A_m accept u iff, in the first m sentences, u has been observed in some INIT context and in some FIN context that are also observed contexts of every y ∈ Y₀ (canonical case: (ε, a v_i) and (the N a v_t, ε)). Then (i) A_m never accepts a non-NP (by Theorem A (A2) in the canonical case; in general, conditional on Conjecture A2′); (ii) A_m accepts a complex NP only after some complex NP has appeared sentence-initially as a subject. Hence its waiting time for any complex-subject generalization equals the first occurrence time of a complex subject in a declarative, whose mean is 1/ρ_init under i.i.d. sampling.

**Proposition T2c (lower bound for any learner).** By Proposition T2a, any learner whose error in 𝔉 at time m is at most δ has error at least (1 − ρ)^m − δ in 𝔉_C, where ρ = rate of sentences with a complex subject (declarative or question). No auxiliary evidence that is free of complex subjects changes this.

### 3. シミュレーション（`06` Exp4、2,000 回平均、q_share = 0.3）

| ps（主語が複雑） | po（目的語が複雑） | put の割合 | 端の学習器 | 両側の学習器 | 直接例 |
|---|---|---|---:|---:|---:|
| 0.01 | 0.2 | 0.1 | 145 | 73 | 331 |
| 0.01 | 0.05 | 0.02 | 162 | 1,443 | 334 |
| 0.003 | 0.2 | 0.1 | 473 | 72 | 1,080 |
| 0.003 | 0.05 | 0.02 | 494 | 1,423 | 1,083 |

（単位：文の数。解析値 1/ρ と一致。）端の学習器と直接例の比はおよそ (1 − q)/q の定数。両側の学習器は目的語の複雑さと put の頻度に依存し、主語の稀さに依存しない。

### 4. T2 の指数分離 [FAILED ROUTE]

共有 B3 のある世界族では、すべての証拠が「文あたりの率」を持ち、深さへの一般化は CFG の代入（閉包）で無料になる。目標のみの学習器でも、複雑主語の疑問文を 1 例見れば同じ閉包で全深さに一般化できる。したがって分離は「率の比」（多項式・定数）であり、指数的にはならない。指数分離を作るには「深さごとに異なる疑問文の制限」を許す世界（共有のない世界）が必要だが、そこでは補助構文も役に立たない（命題 T2a と同じ理由）。依頼書の「確率の設計で結論を埋め込まない」条件のもとでは、自然な指数分離は見つからなかった。

### 5. T3：どの共有機構が必要か

| 機構 | 必要性 | 根拠 |
|---|---|---|
| B1 規則形式（範疇参照） | 必要（データでは選べない） | 命題 L |
| B2 ∀ 合成（概念閉包） | 必要。∃ 合成（代入可能性）では構文を足すほど悪化 | 命題 P |
| B3 構文（位置）間の範疇共有 | 必要。複雑主語が現れるまで検証不能 | 命題 T2a |
| 端の両側（または両側位置）の文脈 | 必要十分（𝔉 で） | 定理 A、命題 I |
| 補助構文の完全性（複雑名詞句を排除しない） | 必要。不完全な構文の混入で一般化が消える | 命題 C |

**誤った共有で負の転移が起きる範囲**：(a) ∃ 合成全般、(b) ∀ 合成でも、単純名詞句だけを許す構文（所有格など重さに敏感な構文）を合成に含めた場合、(c) 長距離抽出のある言語で関係節主語の位置を「安全」とみなした場合（命題 X）。

**構文固有の例外**：命題 C の所有格は「構文固有の例外」の典型。学習者がそれを例外と判定するには、その構文で複雑名詞句が**現れない**ことを証拠として使う必要があり、これは前回の定理 E（不在の罰則）の問題に戻る。

**記述量と経験の交換法則**：今回は得られなかった。得られたのは「文脈の形」の必要十分条件で、量的な交換は率の比（§3）にとどまる。


---

<!-- appendix: 06_EXPERIMENTS.md -->
## 06 計算実験（証明の補助・反例発見）

すべて Python 3 標準ライブラリ。`code/` に実装と生の出力。乱数 seed は 1, 2, 3（Exp2）と 20261204（Exp4）。有限列挙は長さ上限の内側でだけ厳密であり、無限族の証明の代わりにしない [EXPERIMENT ONLY]。

| 実験 | 目的 | 実行 | 出力 |
|---|---|---|---|
| Exp1 厳密閉包 | 文脈の形（INIT / FIN / 主語内部 / 目的語内部 / put 内部）ごとの閉包 C† を、長さ ≤ 16・文脈長 ≤ 8 で厳密計算。POSS・LDX・PUT 変種も | `LMAX=16 KCTX=8 python3 exp1_exact_closures.py` | `exp1_output_L16K8.txt`（`ALL CHECKS PASSED`）、`exp1_output.txt`（長さ 12） |
| Exp2 学習器 | 有限標本（PCFG、m = 100–3000）で ∃ 合成・∀（観測のみ）・∀（MQ）の学習器を形ごとに比較。未知名詞 dog・深い中央埋め込みで汎化を検査 | `python3 exp2_learners.py` | `exp2_output.txt` |
| Exp3 文脈対・近道 | (a) 文頭×文末の全 68 組で {c, c′}† = X か。(b) 窓規則 First_W / Last_W の存在判定（w ≤ 6、長さ ≤ 24） | `LMAX=16 KCTX=8 python3 exp3_pairs_and_shortcuts.py`、`LMAX=24 SKIP_A=1 WMAX=6 …` | `exp3_output.txt`、`exp3_shortcuts_deep_output.txt` |
| Exp4 待ち時間 | 健全な学習器が複雑主語へ一般化できるまでの待ち時間（端・両側・直接） | `python3 exp4_waiting_times.py` | `exp4_output.txt` |

### 主な数値

**Exp1（長さ ≤ 16、|L| = 1,370、|X ∩ 長さ ≤ 8| = 14、|Ctx(Y₀)| = 31）**

| 文脈族 | 文脈数 | 閉包の大きさ | X 以外 | 欠けた NP |
|---|---:|---:|---|---:|
| INIT | 17 | 22 | E 4, K 4 | 0 |
| FIN | 4 | 18 | K 4 | 0 |
| 主語内部 | 8 | 14 | なし | 0 |
| 目的語内部 | 2 | 14 | なし | 0 |
| INIT＋FIN | 21 | 14 | なし | 0 |
| c_I＋c_F（2 文脈） | 2 | 14 | なし | 0 |
| ＋POSS で全文脈 | 41 | 2 | なし | 12（複雑 NP すべて） |
| ＋LDX で主語内部 | 8 | 18 | E 4 | 0 |
| ＋PUT で put 内部 | 4 | 14 | なし | 0 |

目標のみ（単純主語の疑問文だけ）の閉包：単純名詞句 2 個のみ、複雑名詞句 0/12。

**Exp2（m = 3000、3 seed 合計）**

| 学習器 | 複雑 NP | E 外装 | K 外装 | その他 | 保留した NP（dog・深い埋め込み） |
|---|---:|---:|---:|---:|---|
| ∃ 文頭のみ | 36 | 12 | 36 | 12 | — |
| ∃ 文末のみ | 36 | 0 | 36 | 0 | — |
| ∃ 文頭＋文末 | 36 | 12 | 72 | 12 | — |
| ∃ 全文脈 | 36 | 12 | 72 | 44 | — |
| ∀ 観測のみ 文頭＋文末 | 36 | 0 | 0 | 0 | — |
| ∀ MQ 文頭のみ | 45 | 15 | 36 | 0 | 12/12 |
| ∀ MQ 文末のみ | 45 | 0 | 39 | 0 | 12/12 |
| ∀ MQ 文頭＋文末 | 45 | 0 | 0 | 0 | 12/12 |

m = 100 では「∀ 観測のみ 文頭＋文末」の複雑 NP は 7（他は 15–41）：健全さの代償として、文頭で複雑名詞句を見るまで待つ（Exp4 と整合）。

**Exp3**：(a) 68 組すべてで {c, c′}† = X。(b) 長さ 16 では幅 3 の First 規則が存在、長さ 20 では幅 6、長さ 24 では幅 6 でも反例あり（命題 W の構成と同型の反例：文を補文として埋め込む）。

**Exp4**：`05` §3 の表。

### 予想と逆だった点（記録）

- 主語内部の文脈（that の直後・目的語関係節の主語）は、補文の外装で汚染されると予想したが、中核の 𝔉 では汚染されなかった。目的語関係節の主語位置が補文の外装を拒むため（長距離抽出が無い）。LDX を入れると予想どおり汚染された（命題 X）。予想を「安全性は抽出の可否に依存する」と修正。
- 文頭の単一文脈 c_I だけでは、さらに「関係節を補完する外装」（the boy can see the girl who）が入る。文頭の文脈を全部合わせると消える。


---

<!-- appendix: 07_LINGUISTIC_BRIDGE.md -->
## 07 言語学への接続

### 1. 第一対象：英語の助動詞前置と複雑主語

| 項目 | 内容 |
|---|---|
| 学習者が知らないこと | 疑問文の主語の位置に複雑名詞句（関係節つき、中央埋め込みを含む）が入るか、入るならどの助動詞を前置するか |
| 経験すること | 平叙文（主語・目的語・補文・等位）と単純主語の疑問文 |
| 予測すべきこと | Can [the boy who the girl can see] swim? 型の H 形 |
| 直接証拠 | Can the boy who is smiling swim?（複雑主語の極性疑問文） |
| 補助証拠（文頭） | The boy who is smiling can swim.（主語位置の複雑名詞句） |
| 補助証拠（文末） | Look at the boy who is smiling. / That's the doggie that barks.（目的語・述語名詞の複雑名詞句） |
| 補助証拠（両側） | Put the ball that's red in the box.（両側に語がある目的語） |
| 共有の仮定 | 主語位置と目的語位置が同じ名詞句範疇（B3）。目的語・述語名詞の関係節が子どもの入力で多いこと（Diessel & Tomasello）は**独立に**確かめられるが、共有そのものは複雑主語が現れるまで検証できない（命題 T2a） |

### 2. 第二の検証対象：補文と等位接続を含む極性疑問文（独立の予測）

定理 A は、主語範疇を**文頭の分布だけ**から作る学習者に、次の特有の誤りを予測する。
- **E 型（補文の外装）**：The boy can say that the girl can swim → *Can the boy can say that the girl swim?（補文の助動詞を前置し、主節の助動詞を残す）
- **K 型（等位の外装）**：文末の分布だけで範疇を作る学習者は *Can the girl and the dog can swim swim? のような列を許す。

これらは線形規則の誤り（*Is the boy who smiling can swim?）とも、前回の制限 C（複雑主語の疑問文を作らない）とも異なる第三・第四の誤りの型である。子どもの発話にこれらが出るかは**未調査**。

### 3. 反証可能な予測（人工言語実験の設計のみ。実施していない）

**設計**：成人の人工言語学習。語彙は人工語、文法は 𝔉 と同型（補文動詞、等位、主語・目的語関係節）。訓練では複雑主語の疑問文を 0 にし、単純主語の疑問文の数は全条件で固定する。複雑名詞句が現れる位置だけを操作する。
- 条件 I：複雑名詞句は文頭（主語）にのみ現れる。
- 条件 F：文末（目的語）にのみ現れる。
- 条件 IF：両方に現れる。
- 条件 T：両側位置（put X in Y 型）にのみ現れる。
- 対照：複雑名詞句の総数・語彙の重なり・文長を条件間で揃える（単純な頻度・語彙類似で説明されないように）。

**テスト**：(1) H 形の複雑主語疑問文の受理、(2) E 型の受理、(3) K 型の受理、(4) L 形の受理。

| 学習者の型 | 条件 I | 条件 F | 条件 IF | 条件 T |
|---|---|---|---|---|
| ∀ 合成（概念閉包） | H 受理、E も受理 | H 受理、K も受理 | H のみ | H のみ |
| ∃ 合成（代入） | H、E | H、K | H、E、K（最も悪い） | H、（外装の有無による） |
| 共有なし（構文ごと） | 一般化しない | 一般化しない | 一般化しない | 一般化しない |
| 線形バイアス | L | L | L | L |

**反証条件**：条件 IF で E・K の受理が条件 I・F より**減らない**なら、∀ 合成の学習者という仮説は退けられる。逆に増えるなら ∃ 合成を支持する。L の受理率が条件で変わるなら、形の選択はデータに依存している（命題 L に反する）。

倫理：成人参加者、同意、匿名化。子どもへの実験は行わない。

### 4. 実測すべき量（未測定）

- 子ども向け発話で、複雑名詞句（関係節つき）が現れる位置の分布：文頭主語・文末目的語・述語名詞・両側位置（put / give / 前置詞句の前）。
- 補文動詞（say, think, know）の頻度と、補文の主語の複雑さ。
- 定理が要求するのは「両端または両側位置での複雑名詞句」。Diessel & Tomasello の観察（関係節は述語名詞・目的語に偏る）は文末側の証拠が豊富であることを示すが、文頭側・両側位置の証拠量は未測定。

### 5. 競合する説明に対して何を加えるか

- 経験主義（R&C、Perfors）に対して：補助構文の証拠が効くのは「範疇の中身」についてだけで、しかも文脈の形に依存し、∃ 合成では逆効果になる。
- 生得主義（BPYC）に対して：必要な事前制約を B1（範疇参照）・B2（∀ 合成）・B3（共有）に分解した。B1・B3 はデータで選べないことを証明した。B2 は一般的な概念形成の原理として述べられ、言語固有である必要は定理からは出ない。
- 英語一現象の結果を人間言語一般に拡張しない。


---

<!-- appendix: 08_ADVERSARIAL_AUDIT.md -->
## 08 敵対的監査

**同一セッションの自己点検であり、独立査読ではない。**

### 1. 学習理論の観点

| 攻撃 | 判定 | 対応 |
|---|---|---|
| 規則形式 B1（Aux·Z·VP）と共有 B3 を仮定すれば、疑問文の主語 = 平叙文の NP はほぼ答えそのものでは | **当たっている部分がある** | 定理 A は「必要なバイアスの特定」と明記。データが決めるのは範疇の**中身**（補文・等位の外装を除くこと）だけで、B1・B3 は命題 L・T2a でデータから選べないことを証明した |
| MQ つき学習器（Exp2、Thm 4 の設定）は、複雑な平叙文の文法性判断を無料で使っている。それは直接証拠の言い換えでは | 当たっている | MQ の結果は上限比較として扱い、正例のみの健全な学習器では主語位置の複雑名詞句（稀）を待つ必要があることを命題 T2b・Exp4 で示した |
| 直接例を別名で入れていないか | 入れていない | 文頭の補助証拠は**平叙文**の複雑主語で、疑問文ではない。ただしそれも「複雑主語」であり、POS の稀さの問題はそこに移る（T2b） |
| 比較は公正か | 部分的 | Exp4 の端の学習器と直接例の比較は同じ PCFG・同じ文数。両側学習器の速さは B3 によるもので公正な比較ではないと明記 |
| 有限列挙の結果を定理と混同していないか | 区別した | A1–A6、P、C、W、L、T2a は手の証明。A2′、X、I は列挙のみ（ラベル付き） |

### 2. 形式言語の観点

| 攻撃 | 判定 | 対応 |
|---|---|---|
| 有限状態の近道 | 部分的に排除 | 局所窓＋順序選択は任意の幅で不可（命題 W）。合理的関数・正則関数は未解決（U1） |
| 𝔉 の非曖昧性 | 不要 | 定理 A は言語（集合）と導出の存在だけを使う。Lemma 1 は全導出について成り立つ |
| 語彙の多義性・局所標識の重複 | 未対応 | 𝔉 は語彙クラスが互いに素。that が補文標識と関係詞を兼ねる英語の事実は未導入（Lemma 4 の証明は語彙の互いに素に依存） |
| 既存の概念束の言い換えでは | **当たっている** | 技術は Yoshinaka 2015 の C† そのもの。新しいのは文脈の形による必要十分条件と、補文・等位の外装による障害の特定 |
| 一般の文末文脈 A2′ は未証明 | 当たっている | 予想として明記（68 組で確認） |

### 3. 言語学の観点

| 攻撃 | 判定 | 対応 |
|---|---|---|
| 本物の構造依存性を扱っているか | 部分的 | 範疇参照の規則は構造依存規則の一種だが、移動の局所性・島などは扱っていない |
| 共有機構は独立に動機づけられているか | 部分的 | 主語と目的語が同じ名詞句範疇であることは文法論で標準だが、獲得過程で共有が仮定されるかは独立の経験的問題。B3 の検証不能性は証明した |
| 生得主義・経験主義のどちらかを定義で勝たせていないか | 勝たせていない | B1・B3 はデータで選べない（生得主義に有利な点）。B2 は一般的な概念形成でよく、補助構文で範疇の中身が決まる（経験主義に有利な点）。どちらにも不利な点（∃ 合成の失敗、B3 の検証不能性）も示した |
| E 型・K 型の誤りは自然か | 未検証 | 子どもの発話での有無は未調査 |

### 4. 先行研究の観点

Clark–Eyraud（代入可能性）、Yoshinaka 2015（FCP）、Clark 2013（概念束）、Baxter 2000（帰納バイアス学習）、Perfors ら（ベイズ比較）を `01` §3 で四列比較した。既知の特殊化と判定した部分：閉包の計算、FCP による同定、二点法の下界。網羅的な確認は未了（特に Clark & Lappin 2011、Clark の 2010 年代の文脈素性文法の論文群）。

### 5. 実証の観点

直接証拠の頻度（Legate & Yang）以外は**未測定**。主語・目的語・両側位置の複雑名詞句の率、補文動詞の頻度は測っていない。子どもについては何も断定しない。

### 6. 独立査読に回すべき箇所

1. 定理 A の Lemma 2（φ 不変量）と Lemma 4（文末文脈の充填集合）の証明。
2. 命題 W の構成（x₂, x₃ が L(S) に入り、主節助動詞が一意であること）。
3. 予想 A2′ の一般証明、または反例。
4. 「∀ 合成なら構文追加で単調に改善、∃ 合成なら単調に悪化」が、𝔉 以外の自然な文法でも成り立つか。


---

<!-- appendix: 09_FINAL_DECISION.md -->
## 09 採点・判定・次の唯一の命題

点数は主観的ルーブリックで、成功確率ではない。前回の点数に合わせていない。

### 1. 証明済み成果の価値：**52 / 100**

| 項目 | 配点 | 点 | 根拠 |
|---|---:|---:|---|
| 根本問題への回答 | 30 | 18 | 最終の問いに、𝔉 の範囲で分解した答えを与えた：構文横断の証拠は疑問文主語の**範疇の中身**を決められる（二つの端の ∀ 合成、定理 A）。しかし**共有そのもの**（B3）と**規則形式**（B1）は決められない（命題 T2a・L）。前回の「形の選択 対 一般化」の分解に、第三の軸（範疇の中身）を加えた |
| 現実の言語現象への説明力 | 25 | 11 | 補文と等位接続という実在の構文から、E 型・K 型の誤りという新しい予測と、∀/∃ の対比を導いた。CDS の位置分布は未測定、実験は設計のみ |
| 数学的定理の強さ | 20 | 9 | 定理 A は無限族・任意深さで証明つき、命題 W は局所近道を任意の幅で排除。ただし技術は初等的で、一般の文末文脈（A2′）と合理的関数（U1）は未解決 |
| 新規性 | 15 | 6 | 閉包は既知の枠組みの特殊化。文脈の形による FCP の分解、自然な外装による障害、∀/∃ の逆向きの効果は新しい可能性があるが、網羅確認は未了 |
| 実現可能性 | 10 | 8 | 著者の分布学習・FCP（論文 09）の技術にそのまま乗る |

### 2. 旗艦候補が成功した場合の条件付き価値：**63 / 100**

条件：§4 の命題 P★★（端の定理）が一般の文法クラスで証明され、主要部後置言語での鏡像の予測が文献上の事実と整合する場合。数学 9 → 13、新規性 6 → 9、説明力 11 → 14 程度。

### 3. 研究継続の妥当性：**56 / 100**

- 正：問いが言語学から出ていて、反証可能な予測（E・K 型、∀/∃ の対比、位置の操作）がある。著者の論文 09 の FCP の言語に自然に翻訳できる。
- 負：B1・B3 という「残るバイアス」は今回のモデルでは原理的に消えない。POS の謎の「解決」ではなく「必要な事前制約の最小化と、残りの経験の役割の特定」にとどまる見込みが高い。

### 4. 判定：**条件付き GO**

GO の条件（既知の一般論でも正解埋め込みでもない形の定理と、独立の予測）に対し：定理 A は既知の枠組みの中の具体的な必要十分条件で、正解そのものは埋め込んでいない（範疇の中身はデータから計算される）。ただし B1・B3 は仮定である。独立の予測（E・K 型）はある。よって「明確な未証明補題と具体的な証明ルートがある」条件付き GO。

**大目標と現在のモデルの区別**：大目標（POS の解明）は継続。現在のモデル（閉包＋B1–B3）は「範疇の中身」の部分問題の旗艦候補として継続。「共有の検証」は Round 1 の不在の罰則（定理 E）の問題に戻るので、二つのラウンドの結果を一つの分解として統合するのが次の論文の形。

### 5. TCS #1 との比較

TCS #1 の定理は使っていない。最も近いのは論文 09（型つき FCP/FKP）で、定理 A は「文脈を位置の形で型付けしたときの FCP」と読める。09 の技術（文脈数・提示の全長の下界）を P★★ の量的版に使える可能性がある。TCS #1 を超える独立研究とは現時点で言えない。

### 6. 次に証明すべき唯一の命題

**Proposition P★★ (edge theorem for anchored clause grammars).**

*Setting.* Let G be a CFG with start symbol U, a clause nonterminal S, and a nonterminal N that is **anchored**: there is a finite set Y₀ ⊆ L(N) such that every occurrence of a string of Y₀ in a sentence is the yield of an N-node (Lemma 1 analogue). Say G has a **left clausal wrapper** if there are f and a clause-subject position such that S ⇒* f S (right-peripheral clause embedding, e.g. VP → Vc that S), and a **right coordination wrapper** if U ⇒* U g U-wise (e.g. U → S and U). Suppose a homomorphism φ: Σ* → ℤ separates L(N) from L(S) (Lemma 2 analogue).

*Claim.* (i) If G has a left clausal wrapper, then for every C ⊆ Ctx(Y₀) ∩ INIT, C† ⊋ L(N). (ii) If G has a right coordination wrapper, then for every C ⊆ Ctx(Y₀) ∩ FIN, C† ⊋ L(N). (iii) Under the separation hypothesis, for every c_I ∈ Ctx(Y₀) ∩ INIT and every c_F ∈ Ctx(Y₀) ∩ FIN, {c_I, c_F}† = L(N).

- 量化：G は固定、主張は全文脈集合について。
- 成功条件：(iii) の一般証明（A2′ を含む）。右周辺の N 位置が N しか受け付けないことの一般補題が鍵。
- 反証条件：(iii) を満たさない自然な文法（例：that が補文標識と関係詞を兼ねる、前置詞句の付加の曖昧性）の構成。
- 第一手：𝔉 に (a) that 関係節、(b) 前置詞句の付加、(c) 主要部後置の鏡像（補文が動詞の左、等位が左）を加えた三変種で、Exp1・Exp3 を再実行し、どの仮定が破れるかを見る。
- 根拠：成立すれば「補文と等位接続をもつ言語では、構文横断の移送に両端（または両側位置）の分布的証拠が必要十分」が一般定理になり、主要部後置言語では危険な外装が逆の端に移るという類型的予測が出る。

### 7. 完成できなかったこと・取得できなかったもの・保存できなかったもの

- 完成できなかった：A2′ の一般証明、合理的関数の近道の排除（U1）、T2 の指数分離（失敗ルート）、記述量と経験の交換法則、第二現象（一致の attraction、島制約）の形式化。
- 取得できなかった：Clark & Lappin 2011、Crain & Nakayama 1987 本文、構文ネットワーク・統語ブートストラッピングの個別研究、CHILDES。
- 保存：GitHub に push できなかった。ローカル commit、bundle、ZIP、Project 保存のみ（`00_PROGRESS.md`）。


---

## 付録 code/README.md
### Round 2 code — 再現手順

Python 3 標準ライブラリのみ。`code/` で実行する（自作コードなので `-I` は付けない。`fgrammar.py` を同じディレクトリから読み込むため）。

| スクリプト | 内容 | コマンド | 出力 |
|---|---|---|---|
| `fgrammar.py` | 文法族 F と変種（POSS, LDX, PUT）、Earley 認識器、長さ上限つき全列挙 | （モジュール） | — |
| `exp1_exact_closures.py` | 文脈の形ごとの閉包 C† の厳密計算（定理 A, 命題 C, X, I） | `LMAX=16 KCTX=8 python3 exp1_exact_closures.py` | `exp1_output_L16K8.txt`（既定の長さ 12 は `exp1_output.txt`） |
| `exp2_learners.py` | 有限標本での ∃ 合成・∀ 合成（観測のみ / MQ）学習器（seed 1–3） | `python3 exp2_learners.py` | `exp2_output.txt` |
| `exp3_pairs_and_shortcuts.py` | 文頭×文末の全文脈対の検査（A2′）、局所窓の近道の存在判定 | `LMAX=16 KCTX=8 python3 exp3_pairs_and_shortcuts.py`；深い近道検査は `LMAX=24 SKIP_A=1 WMAX=6 python3 exp3_pairs_and_shortcuts.py` | `exp3_output.txt`, `exp3_shortcuts_deep_output.txt` |
| `exp4_waiting_times.py` | 健全な学習器の待ち時間（seed 20261204、2,000 回） | `python3 exp4_waiting_times.py` | `exp4_output.txt` |

実行時間はいずれも数秒（長さ 24 の近道検査で約 1 分）。有限列挙は長さ上限の内側でだけ厳密。
