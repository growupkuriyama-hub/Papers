# PAPER10 TREE GRAMMAR — ROUND 1 FULL (2026-12-05, Round 1d 更新)

統合版。研究ノート全文（00–09, THEOREM_LEDGER, VERIFICATION）、改訂原稿 main.tex の全 LaTeX ソース、実験出力。

- main 履歴: 5650967 → 451fb66（1）→ 5008aa0（1b）→ 642f6fd（1c）→ Round 1d（本ファイルを含むコミット）
- 実験コード: research/round1/tools/


---

<!-- file: research/round1/00_PROGRESS.md -->
# 論文10 Round 1 — 進捗チェックポイント

追記方式。旧記録は消さない。

## 2026-12-05 21:50 JST — 開始

- 目的：論文10（木文法 × 有限代数型付け）の代表木上界・特徴データ移送・学習者一般の指数下界を証明し、`main.tex` を改訂する（依頼書 Round 1）。
- リポジトリ：`growupkuriyama-hub/Papers`、作業ブランチ `10/claude-research-round1-2026-12-05`（ローカルで main から作成）。
- 基点：`main` HEAD = `5650967c931528ff4e1b2e71df46ddaf807884fc`（`git ls-remote` で実測、依頼書記載と一致）。`main.tex` blob = `a528da1c56e85f02f4bce1dde6540d731b64733c`（一致）。
- リモートに専用ブランチは存在しなかった（`git ls-remote` 実測）。
- 権限：clone（読み取り）は成功。GitHub への push 用アクセス付与（add_repo, push）は環境の権限判定で **拒否**。迂回しない。push は行えない前提で、ローカル commit + `git bundle` + 回収 ZIP + 統合 Markdown を早期から作る。
- 環境：python3, pdflatex, latexmk, bibtex あり。
- 現在の状態：論文10の全4ファイルを読了。
- 次の最小作業：02_DEFINITIONS.md（定義の確定）→ Part A の監査。

## 2026-12-05 22:10 JST — 中間〜終盤
- 22:00 までに：01 文献監査、02 定義、03 Part A（Theorem A, D）、04 Part B、05 Part C、06 Part D、07 実験、08 自己査読、THEOREM_LEDGER をそれぞれ commit（ローカル）。
- main.tex 全面改訂、latexmk 成功（10 頁、未定義参照なし、軽微な overfull 3 件 ≤ 11pt）。
- push：`git push` は proxy が 403（"not in this session's authorized repository set"）。再試行・迂回はしない。
- 状態：数学的作業は完了。残り：README/PLAN/PROGRESS 更新（済）、FULL.md、bundle、ZIP、VERIFICATION。

## 2026-12-05 22:30 JST — Round 1b
- push 権限が付与され、main を 451fb66 に fast-forward、研究ブランチも push（ls-remote で一致を確認）。
- 原稿に Prop 3.8 / Example 4.7 / Remark 5.6 / 表1 を追加、Open Problem 7.1 を精密化。12頁、警告なし。
- 次：Open Problem 7.1(a)（Σ={a,b,f}、h_∧ のデータ量）の研究。

## 2026-12-05 22:45 JST — Open Problem 7.1(a) を否定的に解決（証明は本文へ統合中）
- Σ'={a,b,f}、h_∧ でも学習者一般の指数下界が成立する族を発見：L_0={b}、L_k={f(f(u,v),b) : u,v∈L_{k−1}} ∪ {f(u,a) : u∈L_{k−1}}。
- 役割（level-k / inner-k / marker a / marker b）が文脈から一意に決まるので L_n は型なしで代入可能。β_n（サイズ 2^{n+2}−3）が唯一の値1の木。θ = 4n−1。
- 計算確認（tools/exp_marker.py）：n≤4 全列挙で代入可能性、L_n^- ∉ 𝒞_{h⊕}（n≥2）、学習器による再構成、n≤12 で θ・τ の閉形式。

## 2026-12-05 23:00 JST — Round 1c 完了
- 本文 §5.2（Remark 5.6, Lemma 5.7, 5.8, Theorem 5.9, Corollary 5.10）、表・要旨・導入・関連研究・Open Problem 7.1 を更新。14 頁、警告なし。
- 次：一般 marker 補題（2 元 observer の学習データ二分法）。

## 2026-12-05 23:20 JST — Open Problem 7.1 を {a,b,f} で解決（本文へ統合中）
- 役割補題（role lemma）：RTG が (D') 規則の右辺がすべて相異なる（ボトムアップ決定性）かつ (R) 同じ左辺・同じ記号の二規則は2箇所以上の引数で異なる、を満たせば L(G) は型なしで代入可能（0-可逆性に類似）。ランダム検証 723 文法で反例 0。
- 非 affine の 8 演算は対称性（文字交換＋値否定、鏡映）で AND / NAND / x∧¬y の 3 軌道。各基本族を設計し、全 8 演算で：役割条件、代入可能性（n≤4 全列挙）、唯一の稀値木（2^{n+2}−3）、θ ≤ 8n を確認。
- 帰結：Σ'={a,b,f}、h(a)≠h(b) の 2 元 observer について、学習データ多項式 ⇔ f が affine ⇔ 代表長多項式。

## 2026-12-05 23:40 JST — Round 1d 完了
- Lem 5.11（役割補題）、Thm 5.12（データ二分法）、Cor 5.13 を本文に追加。15 頁、警告なし。判定 GO。

---

<!-- file: research/round1/01_LITERATURE_AUDIT.md -->
# 01 — 文献監査（Round 1, 2026-12-05）

方針：取得範囲を明記。本文未取得のものは「未取得」。新規性は確定しない。

| # | 文献 | 取得範囲 | 関連する定義・定理 | 今回との差 |
|---|---|---|---|---|
| 1 | R. Yoshinaka, General Perspective on Distributionally Learnable Classes, MoL 2015, pp. 87–98, doi:10.3115/v1/W15-2308, https://aclanthology.org/W15-2308/ | PDF を WebFetch（要約モデル経由、全文精読ではない） | Σ-grammar G=⟨N,σ,F,P,I⟩、規則 X₀←f⟨X₁..Xn⟩、substructure/context は導出の yield。Definition 1 substitutable（Clark–Eyraud 型）。Theorem 1：substitutable Σ-languages は正例から極限同定可能。Lemma 3：特徴集合 D* は各非終端・各規則に一例、\|D*\| ≤ \|P*\|+\|N*\|。Assumptions 1–7（多項式時間の分解・合成、arity 有界、yield サイズが導出サイズの多項式 等）。RTG は明示的事例として扱われていない（要約による）。1-hole 導出文脈は扱われる。 | 本論文の B1/B2（型付き再構成と特徴標本）は Theorem 1 / Lemma 3 の**型付き・木版の直接特殊化に近い**。新しいのは ①observer による型付き代入可能性、②総ノード数の明示的上界（τ 経由）、③代数構造による τ の多項式性（Part A）、④学習者一般の指数下界（Part C）。Theorem 1 の証明全体は未精読。 |
| 2 | A. Clark, R. Eyraud, Polynomial Identification in the Limit of Substitutable Context-free Languages, JMLR 8 (2007) 1725–1745 | 書誌・要旨のみ確認（本文未取得） | 多項式特徴集合による polynomial identification in the limit。 | 文字列・非型付き。set-driven 再構成の原型。 |
| 3 | A. Clark, M. Kanazawa, G. Kobele, R. Yoshinaka, Distributional Learning of Some Nonlinear Tree Grammars, Fundamenta Informaticae (2016), DOI 10.3233/FI-2016-1391（NII TR 2015-004E） | 検索結果の要旨断片のみ（本文未取得） | 非線形木文法（parallel RTG, IO CFTG）の分布学習。substructure/context 抽出が問題。 | 本論文は**線形（正規）木文法のみ**。非線形の議論は扱わない。 |
| 4 | M. Kanazawa, R. Yoshinaka, Distributional Learning and Context/Substructure Enumerability in Nonlinear Tree Grammars (FG 2015) | 未取得 | 列挙可能性 | 背景のみ。介入しない。 |
| 5 | A. Kasprzik, R. Yoshinaka, Distributional learning of simple context-free tree grammars, ALT 2011, LNCS 6925, doi:10.1007/978-3-642-24412-4_31 | 要旨のみ | CFG の分布学習技法を simple CFTG に適用。 | 木の substitutable 学習の先行例。RTG は simple CFTG の特殊ケースとみなせる可能性 → **非型付き木代入可能クラスの学習可能性自体は既知とみなすべき**。量的下界・observer は扱っていないと思われるが未確認。 |
| 6 | D. López, J. M. Sempere, P. García, Inference of reversible tree languages, IEEE TSMC-B 34(4) (2004) 1658–1665 | 書誌のみ（Kasprzik–Yoshinaka 参考文献から） | reversible tree languages | 未取得。 |
| 7 | J. Besombes, J.-Y. Marion, Learning tree languages from positive examples and membership queries, TCS 382 (2007) 183–197 | 要旨のみ | 正例＋所属質問で全正規木言語 | 学習モデルが異なる（所属質問あり）。 |
| 8 | H. Fernau, Learning tree languages from text, RAIRO-ITA (2007) | 要旨のみ | 正例からの正規木言語の部分クラス | 未取得。 |
| 9 | TATA（Comon et al., Tree Automata Techniques and Applications） | 未取得・版未確認 | 積構成、空判定 | **本文では TATA の定理番号を引用しない**。必要な事実（積文法、最短木の高さ bound）は自足的に証明する。 |
| 10 | Davenport 定数（例：arXiv 2109.10300 の定義節, arXiv 2401.04607 の非可換版） | 定義の確認のみ | D(H)：任意の長さ ≥ D(H) の列が非空零和部分列を持つ最小長。D(H) ≤ \|H\|。非可換群の small/large Davenport 定数 | Part A で D(H)−1 への改良に使用。証明は自足的（\|H\| 版は鳩の巣、D(H) 版は定義そのもの）。 |
| 11 | 02-v3（本リポジトリ） | 該当節を読了：abstract、Prop. rare-type（行 597–）、3文字倍増族、LG 境界 | 文字列での rare-type 下界（L∖m が同クラス、任意 set-driven）。U_1 typing で指数データ。LG ⇔ 多項式。 | **Part C の下界論法は 02-v3 Prop. rare-type の木版**。新しいのは、木の分岐により「型1の葉記号が1つだけ」の U_1 型 observer でも指数下界が出る点（文字列の Theorem B と対照）。 |
| 12 | 02-v4（本リポジトリ） | Def. characteristic sample, Prop. rare-type (行 1361–) | 特徴標本の定義（本論文と同一）、rare-type | 定義を共有。 |

## 検索したが特定できなかったもの
- 「有限代数の値制約付き最短木」「群ラベル付き木文法の最短導出に対する零和論法」を直接扱う文献は、検索（3クエリ）では見つからなかった。群ラベル付きグラフの零和問題（Weißauer, arXiv 1610.04407 等）や one-counter automata の最短語（arXiv 1510.05460）は近い話題だが、木文法の型付き代表の多項式上界ではない。**見つからなかったことは新規性の証拠ではない。**
- 重み付き木オートマトン（WTA）の最短導出の文献は未精査。

## 新規性の暫定評価
- B1/B2：既知の直接特殊化（Yoshinaka 2015 Thm 1 / Lemma 3、Kasprzik–Yoshinaka 2011、02 系列の型付き再構成）。技術的移送補題として扱う。
- Part C の論法：02-v3 Prop. rare-type の木版。族そのもの（2元 AND observer、θ = n+1）は 02 の文字列族とは別物で、文字列の「型1の文字が1つなら多項式」との対照は木特有。
- Part A：零和/Davenport 論法を木の型付き代表に用いること自体の新規性は未確定（既存の pumping/零和の合成として既知の可能性あり）。非可換群の線形語演算への拡張は今回の作業での新しい観察だが、先行研究の未確認。

---

<!-- file: research/round1/02_DEFINITIONS.md -->
# 02 — 定義・測定法の確定（Round 1, 2026-12-05）

本ファイルの定義は `main.tex` 改訂版 §2 と一致させる。

## 2.1 木・文脈・サイズ
- Σ：有限 ranked alphabet。Σ_k は arity k の記号。r = 最大 arity（文法の規則で使われるもの）。
- T_Σ：ground terms。|t| = 展開木のノード数（DAG 圧縮長・高さ・記述長とは区別）。
- 1-hole context：□ をちょうど一回含む項。恒等文脈 □ を許す。|c| = □ 以外のノード数。c[t] は代入。|c[t]| = |c| + |t|。
- 固定符号化（前置記法で記号を1トークン）ではトークン長 = ノード数。括弧付き符号化でも高々定数倍（≤ 3|t|）。

## 2.2 有限 Σ 代数と observer
- 𝒜：有限 Σ 代数（carrier A、各 f∈Σ_k に f^𝒜: A^k → A）。h: T_Σ → 𝒜 は一意な準同型。q = |A|（carrier の大きさ）。h(T_Σ) は部分代数で、到達可能な型の集合。定理中の q は carrier 全体の大きさ（上界として安全）。
- 文脈 c は h に関して単項多項式写像 p ↦ h_c(p) を誘導し、h(c[t]) = h_c(h(t))。（帰納法：c=□ は恒等、c = f(t₁,…,c',…,t_k) なら h_c(p) = f^𝒜(h(t₁),…,h_{c'}(p),…).）したがって h(t)=h(u) ⇒ h(c[t]) = h(c[u])。

## 2.3 正規木文法（RTG）
- G = (N, Σ, P, S₀)、規則は A → f(A₁,…,A_k)（k=0 を含む）、開始記号は一つ、unit rule なし。各子は独立に導出（同一部分木の強制コピーではない）。
- L_G(A)：A から導出される木の集合。L(G) = L_G(S₀)。
- productive：L_G(A) ≠ ∅。reduced：全非終端が productive かつ S₀ から到達可能。
- m = |N|、P = |規則|、||G|| = Σ_ρ (1 + arity(ρ))（記号名を定数トークンと数える）。名前のビット長を含めても O(||G|| log ||G||)。
- θ(G) = max_A min{|t| : t ∈ L_G(A)}（全非終端 productive のとき）。
- 型付き対 (A,p) が realized ⇔ ∃ t ∈ L_G(A), h(t) = p。
- τ(G,h) = max_{(A,p) realized} min{|t| : t ∈ L_G(A), h(t) = p}。τ ≥ θ。

## 2.4 型付き代入可能性
- D_L(t) = {c : c[t] ∈ L}。
- L は h-substitutable（クラス 𝒞_h、正規なものは 𝒞_h^reg）⇔ ∀ t,u ∈ T_Σ：h(t)=h(u) かつ D_L(t)∩D_L(u) ≠ ∅ ⇒ D_L(t) = D_L(u)。
  - 全 ground terms に量化（導出内部の非終端に限らない）。D_L(t)=∅ の t は条件に自明に寄与しない。したがって「L の木の部分木」だけに量化しても同値（D_L(t) ≠ ∅ ⇔ t がある L の木の部分木）。
  - 強い認識合同（常に D 一致）とは異なる：共起があるときだけ一致を要求。
- 合同性（Lemma N）：D_L(s_j) = D_L(t_j)（全 j）⇒ D_L(f(s⃗)) = D_L(f(t⃗))。h の一致は不要。

## 2.5 学習モデル
- 正例のみ。set-driven operator B：有限 S ⊆ T_Σ ↦ RTG B(S)（S の集合のみに依存）。順序・重複・所属質問・負例・構文 oracle・真の非終端は与えない。h（固定 observer）は既知。
- 特徴標本（02-v4 Def. と同じ）：有限 K ⊆ L が B と L の characteristic sample ⇔ ∀ 有限 S（K ⊆ S ⊆ L）で L(B(S)) = L。
- 総サイズ ||K|| = Σ_{t∈K} |t|（展開ノード数）。個数 #K とは別。
- 更新時間：入力 S の総サイズ n_S = Σ_{t∈S}|t| に対する時間。
- Gold 型：text・learner・TxtEx・locking sequence（Blum–Blum）は 02-v4 と同じ。下界は locking sequence 版も与える。

## 2.6 正規化について
- 依頼書の通り「1開始記号・unit rule なし」で進める。unit rule を含む文法は ε 除去と同様に除去でき、非終端数は不変、規則数は高々 m 倍になるが、本ラウンドでは扱わない（本文で仮定として明記）。
- 上界定理は「G が全非終端 productive」で述べる（θ が有限になるため）。到達可能性は Part B の trim で処理。

---

<!-- file: research/round1/03_REPRESENTATIVE_BOUNDS.md -->
# 03 — Part A：代表木の代数的上界（Round 1, 2026-12-05）

状態：**A1 監査済み（正しい）／A2 監査済み（正しい、より簡単な証明に置換）／A3 証明済み（affine を超えて非可換群の線形語演算まで拡張）／2元代数の二分法 証明済み（追加目標）**。本文 §3 に掲載。

## A1. AND/XOR 分離の監査
G_n：A₀→a|b、A_i→a|f(A_{i−1},A_{i−1})、h(a)=0、h(b)=1。
- θ(G_n)=1（各 A_i→a）。
- AND：A_i の型1の木は a を使えない（型0）ので f(t₁,t₂) で t₁,t₂ ともに A_{i−1} の型1。帰納法で唯一の型1の木は全葉 b の完全二分木、サイズ 2^{i+1}−1。最大は (A_n,1)。型0は1ノード。τ=2^{n+1}−1。✔
- XOR：s₀=1、s_i = 1 + s_{i−1} + 1（型1子と型0子 a）、かつ型1は奇数個の型1子を要するので最小は1個。s_i=2i+1。型0は1ノード。τ=2n+1。✔
- 計算確認：E2a（n=0..12 で閉形式一致）。
- 注意：G_n の言語は**型付き代入可能性が未確認**で、Part C ではこの族を使わない（下記 05 で別族を構成）。実際 AND の G_n 言語は h_∧ に関して代入可能でない（E3 で反例を記録）。

## A2. 原稿の加法的 observer 上界の監査
原稿の証明（canonical derivation と lex tie-break）を点検：
1. 「canonical derivation の部分導出も canonical」：同サイズで前置順の規則列が辞書順で小さい部分導出に置き換えると、同じ長さの区間が同じ位置に入るので全体も辞書順で小さくなる。✔
2. active node の祖先閉性：親が inactive（＝canonical）ならその部分導出はすべて canonical。✔
3. 反鎖の同時置換：各置換は (サイズ, 辞書順) で厳密改善。全て同サイズなら最も左の変更区間で辞書順が小さくなる。✔
4. 零和：q 個から q+1 個の部分和（空を含む）→ 非空零和部分列。✔
5. path：同じ (非終端, 型) の反復なし。✔
6. 数え上げ：active 反鎖 ≤ q−1、path ≤ mq ⇒ active ≤ (q−1)mq。maximal inactive 部分木は active の子に根を持ち、各 ≤ θ。✔
- 判定：**正しい**。ただし tie-break は不要。下の A3 の証明（「大きい」ノード |t_v|>θ を使う）では最小サイズの木と任意の導出を一つ選べば済み、上界も改良される。

## A3. 拡張：線形群語演算（証明済み）

### 定義
有限群 G（演算 ·、単位 1）。演算 f^𝒜: G^k→G が **linear word operation** ⇔ ある置換 π∈S_k、a₀,…,a_k∈G、各 ψ_j が G の自己準同型または反自己準同型（ψ(xy)=ψ(y)ψ(x)）であって
  f^𝒜(p₁,…,p_k) = a₀ ψ₁(p_{π(1)}) a₁ ψ₂(p_{π(2)}) ⋯ ψ_k(p_{π(k)}) a_k。
（k=0 は定数。）全演算がこの形の代数を **linear group observer** と呼ぶ。G がアーベルなら、これはちょうど affine 演算 b+Σφ_j(p_j)（φ_j∈End G）。
κ(𝒜) := D(G)（G アーベル、Davenport 定数）, |G|（一般）。常に κ ≤ q。

### Lemma A1（多穴文脈の語表示）
各穴 □₁..□_s がちょうど一回現れる線形 s-文脈 C に対し、置換 σ、g₀..g_s∈G、自己/反自己準同型 Ψ₁..Ψ_s が存在して
  h(C[t₁,…,t_s]) = g₀ Ψ₁(h(t_{σ(1)})) g₁ ⋯ Ψ_s(h(t_{σ(s)})) g_s。
証明：C の構造帰納法。C=□₁ は自明。C=f(C₁..C_k)（穴なしの C_j は基底項で値は定数）：f の語表示に C_j の語表示を代入。自己準同型は語を順序を保って写し、反自己準同型は順序を逆にして写す（定数は定数へ）。自己/反自己準同型の合成はまた自己/反自己準同型。各穴は一つの C_j にのみ現れ、f の各引数は一度だけ現れるので、結果は各穴がちょうど一回の語。∎

### Lemma A2（位置ごとの変化の共役移送）
F(x₁..x_s)=g₀Ψ₁(x_{σ(1)})g₁⋯Ψ_s(x_{σ(s)})g_s、基準値 v_i と新値 v'_i。位置 j について P_j = g₀Ψ₁(v_{σ(1)})g₁⋯Ψ_j(v_{σ(j)})（元の値での接頭積）、δ_j = Ψ_j(v_{σ(j)})^{-1}Ψ_j(v'_{σ(j)})、ε_j = P_j δ_j P_j^{-1}。U⊆{1..s} で i∈U を新値にした値を F_U とすると
  F_U = (∏_{j=1..s, σ(j)∈U} ε_j)·F_∅（積は j の昇順）。
証明：j による帰納法で「新値を入れた語の長さ j の接頭積 = (∏_{i≤j,σ(i)∈U} ε_i)·P_j」を示す。j→j+1 では右に g_j·Ψ_{j+1}(·) を掛け、変更があれば P_{j+1}δ_{j+1} = (P_{j+1}δ_{j+1}P_{j+1}^{-1})P_{j+1}。最後に g_s を掛ける。∎
アーベル群では ε_j = δ_j で F_U = F_∅ + Σ_{U} ε。

### Lemma A3（零積ブロック）
長さ ℓ ≥ |G| の任意の列 ε₁..ε_ℓ に対し 1≤a≤b≤ℓ で ε_a⋯ε_b = 1（接頭積 ℓ+1 個の鳩の巣）。アーベルなら ℓ ≥ D(G) で非空零和部分列（D の定義）。∎

### Theorem A
𝒜 が linear group observer、G の全非終端が productive、μ = realized pair 数（≤ mq）、r = 最大 arity。このとき
  **τ(G,h) ≤ θ + (κ−1)·μ·(1+(r−1)θ)  ≤ θ + (q−1)·mq·(1+rθ)。**
証明：
1. (A,p) realized、t を L_G(A)∩h^{-1}(p) の最小サイズの木、導出を一つ固定。各ノード v に N(v)（非終端）と t_v（部分木）。
2. Path：祖先 u と子孫 v が (N(u),h(t_u)) = (N(v),h(t_v)) なら u に t_v を入れた木は L_G(A) に入り（導出を差し替え）、型は h(c[t_v])=h_c(h(t_v))=h_c(h(t_u)) で不変、サイズは真に減少。矛盾。よって任意の根–葉 path のノード数 ≤ μ。
3. 大きいノード：|t_v| > θ。祖先閉（祖先の部分木は真に大きい）。B := 大きいノードの集合。
4. 反鎖：大きいノードの反鎖 U が |U| ≥ κ とする。各 v∈U に w_v ∈ L_G(N(v)) で |w_v| ≤ θ < |t_v|。C を U の部分木を穴にした線形 |U|-文脈とし、Lemma A1–A3 で非空 U'⊆U を選び、U' の部分木だけ w_v に置換しても根の型不変（非可換では語順で連続するブロック、アーベルでは零和部分列）。得た木は L_G(A) に入り、サイズ真に減少。矛盾。よって |U| ≤ κ−1。
5. 数え上げ：B が空なら |t| ≤ θ。B が非空なら B は根を含む根付き木で、葉は反鎖（≤κ−1 個）、各ノードは B の葉への path 上にあり path ≤ μ ノード、よって |B| ≤ (κ−1)μ。B に属さない子の数 = Σ_{v∈B}arity(v) − (|B|−1) ≤ (r−1)|B|+1、各部分木 ≤ θ。|t| ≤ |B| + ((r−1)|B|+1)θ = θ + |B|(1+(r−1)θ)。∎

補足：
- ψ が非単射でもよい（零写像も可：g≡定数、射影 f(p,q)=p は affine）。
- 原稿の上界 θ+(1+rθ)(q−1)mq は系として従う。
- 一般有限代数での指数上界：path ≤ μ より τ ≤ (r^μ−1)/(r−1)（r≥2）。標準的 pumping であり新規性の中心ではない。
- 実験 E2b：Z2, Z3, Z4, Z2×Z2, Z5, Z6, S3（自己＋反自己準同型）で各 ~220 個のランダム RTG、違反 0、τ/上界 ≤ 0.67。

## A4. 2元代数の二分法（追加目標、証明済み）
**Theorem D.** Σ 任意（有限 ranked）、𝒜 は 2 元 Σ 代数で h: T_Σ→𝒜 全射。
(i) 全演算が Z₂ 上 affine ⇒ P(𝒜)：τ ≤ θ + μ(1+(r−1)θ)（κ = D(Z₂) = 2）。
(ii) ある演算が非 affine ⇒ E(𝒜)：||G_n|| = O(n)、θ(G_n) = O(1)、τ(G_n,h) ≥ 2^n の族が存在。
証明 (ii)：
1. 非 affine の k 項 Boolean 関数は、ある二変数以外を定数に固定して得られる二項関数が非 affine（GF(2) 上で affine ⇔ 全ての二階差分 Δ_iΔ_j f ≡ 0；非零な点 x, i, j をとり他の座標を x の値に固定）。h 全射なので各値 c∈{0,1} の基底項 κ_c が存在（サイズは 𝒜 にのみ依存する定数）。
2. 非 affine 二項 Boolean 関数はちょうど f(p,q) = ((p⊕α)∧(q⊕β))⊕γ の 8 個（AND 型）。
3. α=β=γ：出力 ¬γ ⇔ 両入力 ¬γ。A₀→κ₀|κ₁、A_i→κ_γ | f(A_{i−1},A_{i−1})（固定引数は κ で埋める）。型 ¬γ の最小木は s_i ≥ 2s_{i−1}。
4. それ以外：α≠γ なら N(p)=f(p,κ_{¬β}) = p⊕1（否定）、α=γ かつ β≠γ なら N(p)=f(κ_{¬α},p) が否定。否定ガジェットを入力・出力に必要に応じて挟み「出力1 ⇔ 両入力1」の定数サイズ AND ガジェットを作る。A_i → κ₀ | AND(A_{i−1},A_{i−1})。型1最小サイズ ≥ 2^n。
5. 基底項 κ_c とガジェットの中間ノードを非終端で表す（unit rule なし）。非終端数・規則数 O(n)（定数は 𝒜 依存）、θ = O(1)。∎
- 実験 E2c：Σ={a,b,f}, h(a)=0, h(b)=1 の非 affine 8 演算すべてで n=1..10 の τ ≥ 2^n を確認（n=10 で τ=2047..6139）。
- 制限：Theorem D は**代表長**の二分法。特徴データの二分法は AND の場合のみ Part C で証明。他の 7 演算・一般署名での学習データ下界は未証明（open）。
- 文字列の 02-v3 Theorem B（U₁ typing で型1の文字が1つなら多項式）とは対照的：木では h(b)=1 の葉が1つだけでも AND は指数（分岐が全葉の一致を要求するため）。ただし文字列の連接は結合的で、木の f は自由な二項記号である点が異なるので、直接の反例ではなく「移送されない」ことの例。

## 探索（反証候補）
- E2d：S3 の交換子 f(p,q)=[p,q]（非線形：変数の反復あり）、族 A_i→a|f(A_{i−1},A_{i−1}) では τ=2n+1（線形）。この族は敵対的でなく、非線形群多項式の分類は未解決。

---

<!-- file: research/round1/04_RECONSTRUCTION_AND_UPPER_TRANSFER.md -->
# 04 — Part B：再構成器と特徴データ上界（Round 1, 2026-12-05）

状態：**B1 証明済み（健全性・単調性・計算量）／B2 証明済み（特徴標本と総ノード数上界）／B3 系として統合**。本文 §4。
位置づけ：Yoshinaka 2015 Theorem 1 / Lemma 3 と 02 系列の型付き再構成の**木版の直接特殊化に近い技術的移送補題**。新規性の中心ではない。

## B1. 再構成器 B_h
入力：有限 S ⊆ T_Σ。Sub(S) = S の木の全部分木（相異なる木）。
- t ~ u ⇔ h(t) = h(u) かつ ∃ c：c[t], c[u] ∈ S。≡ = Sub(S) 上の ~ の反射推移閉包。
- RTG B_h(S)：非終端 = ≡-類 [t]、規則 [t] → f([t₁],…,[t_k])（t = f(t₁..t_k) ∈ Sub(S) ごと）、開始集合 {[t] : t ∈ S}。複数開始は新記号 S★ を導入して各開始類の規則を複製すれば単一開始 RTG になる（サイズは高々2倍）。S=∅ なら空言語。
- G と h 以外の目標情報は使わない（h は固定で既知）。

### Lemma N（合同性）
D_L(s_j) = D_L(t_j)（j=1..k）⇒ D_L(f(s⃗)) = D_L(f(t⃗))。
証明：一つずつ置換：c[f(s₁,…,s_{j−1},s_j,t_{j+1},…)] ∈ L ⇔ c[f(…,t_j,…)] ∈ L、文脈 c[f(s₁..s_{j−1},□,t_{j+1}..)] に D の一致を適用。∎

### Theorem B1（健全性）L ∈ 𝒞_h、有限 S ⊆ L ⇒ L(B_h(S)) ⊆ L。
証明：(i) t ~ u なら c ∈ D_L(t)∩D_L(u) かつ h 一致なので D_L(t)=D_L(u)。≡ でも同じ。(ii) 主張：類 X から導出される任意の木 s に対し、ある t∈X で D_L(s) = D_L(t)。導出の帰納法：最上規則 X→f(X₁..X_k) は t = f(t₁..t_k) ∈ X から来る。帰納法の仮定で s_j に対し t'_j ∈ X_j で D(s_j)=D(t'_j)=D(t_j)（同類）。Lemma N で D(s) = D(t)。(iii) 開始類 X は t₀ ∈ S ⊆ L を含み、□ ∈ D(t₀) = D(s)。∎
（h の一致は (i) でのみ使う。）

### Theorem B2（単調性）S ⊆ S' ⇒ L(B_h(S)) ⊆ L(B_h(S'))。
Sub(S) ⊆ Sub(S')、~_S ⊆ ~_{S'}。類写像 [t]_S ↦ [t]_{S'} は規則・開始を保つ。∎

### 計算量
n_S = Σ_{t∈S}|t|。(1) 部分木の正準 ID：葉から (f, 子ID列) をキーに辞書（完全比較、hash 衝突による誤同一視なし）。(2) 出現ごとの文脈 ID：根は □、子 j の文脈キー = (親の文脈 ID, f, j, 兄弟 ID 列)。穴の親での分解が一意なので「文脈 ID が等しい ⇔ 文脈が等しい」（穴の深さに関する帰納法）。(3) h は表引きで下から計算。(4) (文脈 ID, 型) ごとに部分木 ID を union-find で併合。(5) 規則出力。平衡探索木で O(r·n_S·log n_S)、規則数 ≤ n_S。

## B2. 特徴標本
G：L の RTG、全非終端 productive。𝒜 任意の有限代数。
- 細分化 G×h：非終端 (A,p)、規則 (A,p)→f((A₁,p₁),…,(A_k,p_k))（A→f(A₁..A_k) ∈ G かつ f^𝒜(p⃗)=p）、開始 (S₀,p)。L_{G×h}((A,p)) = L_G(A)∩h^{-1}(p)（帰納法）。
- trim：productive（= realized）かつ開始から到達可能な状態だけ残す。N = 状態数 ≤ μ ≤ mq、P' = 規則数 ≤ Σ_ρ q^{arity ρ} ≤ P q^r。
- 任意の t ∈ L は G×h の導出（各ノードに型を付けたもの）を持ち、その全状態は productive かつ到達可能 → trim 後も L(G×h trim) = L。
- 代表 r_x：L(x) の最小木、|r_x| ≤ τ。
- アクセス文脈 c_x：開始状態から x への最短の状態列 z=x₀,…,x_ℓ=x（各段は規則 x_i → f(…,x_{i+1},…)）、兄弟を代表で埋める。ℓ ≤ N−1、|c_x| ≤ ℓ(1+(r−1)τ)。c_x[s] ∈ L（∀ s ∈ L(x)）。開始状態なら c_x = □。
- K := {c_x[r_x] : x} ∪ {c_x[f(r_{x₁},…,r_{x_k})] : 規則 x → f(x₁..x_k)}。

### Theorem B3（完全性）K ⊆ L で、K ⊆ S ⊆ L なら L(B_h(S)) = L（L ∈ 𝒞_h のとき）。
証明：⊆ は B1。⊇：単調性により L ⊆ L(B_h(K)) を示せば十分。φ(x) := [r_x]_K。各規則 ρ: x→f(x⃗) について s_ρ = f(r_{x₁}..r_{x_k}) ∈ Sub(K)、c_x[s_ρ], c_x[r_x] ∈ K、h(s_ρ) = f^𝒜(p⃗) = p = h(r_x) ⇒ s_ρ ~ r_x。よって B_h(K) に規則 φ(x) → f(φ(x₁),…,φ(x_k))。開始 x では r_x = c_x[r_x] ∈ K なので φ(x) は開始類。G×h trim の導出は B_h(K) の導出へ写る。∎

### サイズ
#K ≤ N + P'。各要素 ≤ (N−1)(1+(r−1)τ) + 1 + rτ ≤ N(1+rτ)。
**||K|| ≤ (N+P')·N·(1+rτ) ≤ (mq + Pq^r)·mq·(1+rτ)。**
q, r 固定なら O(||G||²·(1+τ))（m, P ≤ ||G||）。

### Corollary B4（Part A と合成）
𝒜 が linear group observer なら τ ≤ θ + (κ−1)μ(1+(r−1)θ) なので
||K|| ≤ (μ + Pq^r)·μ·(1 + r(θ + (κ−1)μ(1+(r−1)θ)))、q,r 固定で O(||G||³(θ+1))。

### Remark B5（極限同定）
- 内容に B_h を適用する learner は行動的正しさ（ある時点以降の全仮説が L を生成）で同定。
- 保守的版（現仮説が新データを生成する限り変更しない）は TxtEx で同定：仮説は常に健全。変更しないまま止まれば、L∖L(H) の要素が現れないので L(H)=L。内容 ⊇ K 以降の変更で正しい仮説に移り、以後健全かつ完全なので変更しない。

## 実験 E4
- L_n, L_n^-（h_∧、n=0..3）：構成した K で L(B(K)) = L（有限性判定＋全列挙で厳密）、K ⊆ S' ⊆ L のランダム上集合 5 個でも一致。
- h^{-1}(F)（Z₂, Z₃, Z₄ 上ランダム affine）：無限言語、部分集合構成による厳密な言語等価判定で 12/12 一致。
- 実測 ||K|| は上界 (N+P')N(1+rτ) を大きく下回る（例 L_3：100 vs 6944）。

---

<!-- file: research/round1/05_EXPONENTIAL_DATA_LOWER_BOUND.md -->
# 05 — Part C：学習者一般の指数的特徴データ下界（Round 1, 2026-12-05）

状態：**依頼書の3元族 C1–C4 は監査の結果正しい。さらに 2 元（AND）observer に改良した族で証明し、こちらを本文の主定理にした。locking sequence 版（set-driven でない learner）にも拡張。**

## 依頼書の 3 元族（C1–C4）の監査
- C1 の h（g≡0、f(1,1)=1、それ以外 2）、T_i の定義、全葉深さ i：正しい。
- C3：部分木のレベルの一意性、型 0 ⇔ g^i(a)、型 1 ⇔ b_i、型 2 その他：正しい。型 2 の木 t は f 根で、文脈 e で e[t] ∈ T_n のとき穴の祖先はすべて f（g の下は純 g-chain で型 0 のみ）なので、同レベルの任意の木で置換可能。✔
- フィルタ補題と L_n^- = T_n ∩ h^{-1}{0,2}：✔
- C4：✔
- 計算確認：n=0..3 で T_n, T_n^- ともに h3-代入可能（全列挙）。T_n は**型なしでは代入可能でない**（n≥1、g^k(a) と f-木が共通文脈を持つが分布が違う）。
- 判定：正しい。ただし下記 2 元版の方が単純で強い（carrier 2、型なしでも代入可能、AND vs XOR の同サイズ分離が直接得られる）ので本文では 2 元版を採用。3 元版は THEOREM_LEDGER に「正しい（本文不掲載、2元版に置換）」として記録。

## 2 元版（本文 Theorem C）
Σ = {a, b (0項), g (1項), f (2項)}。h_∧：carrier {0,1}、a↦0, b↦1, g^𝒜 ≡ 0, f^𝒜 = ∧。
比較 h_⊕：同じ signature・carrier、g^𝒜 ≡ 0, f^𝒜 = ⊕（affine over Z₂）。

- L_n := {t ∈ T_Σ : t の全ての葉の深さがちょうど n}（深さは根から辺数）。
- b_n：全葉 b の高さ n の完全二分木（f のみ）、|b_n| = 2^{n+1}−1。
- L_n^- := L_n ∖ {b_n}。

### Lemma C1（L_n の再帰的記述と文法）
L_0 = {a,b}、L_i = {g(u) : u ∈ L_{i−1}} ∪ {f(u,v) : u,v ∈ L_{i−1}}。
文法 G_n：A₀ → a | b、A_i → g(A_{i−1}) | f(A_{i−1},A_{i−1})（1≤i≤n）、開始 A_n。非終端 n+1、規則 2n+2。
G_n^-：上に B₀ → a、B_i → g(A_{i−1}) | f(B_{i−1},A_{i−1}) | f(A_{i−1},B_{i−1})、開始 B_n。非終端 2n+2、規則 5n+3。
L(B_i) = L_i ∖ {b_i}（帰納法：g(u) ≠ b_i、f(u,v) ≠ b_i ⇔ u ≠ b_{i−1} または v ≠ b_{i−1}）。
θ：A_i, B_i の最短木はともに g^i(a)（サイズ i+1）。θ(G_n) = θ(G_n^-) = n+1。全非終端は productive かつ到達可能（A_i は B_{i+1}→g(A_i) から、B_i は B_{i+1}→f(B_i,A_i) から）。
τ(G_n, h_∧) = 2^{n+1}−1（b_n は L_n の唯一の型 1 の木：g の下は型 0、f(u,v) が型 1 ⇔ u,v ともに型 1）。

### Lemma C2（L_n は（型なしで）代入可能）
t の全葉が同じ深さ k にあるとき「k-平衡」と呼ぶ。
- D_{L_n}(t) ≠ ∅ ⇒ t は k-平衡（k ≤ n）かつ D_{L_n}(t) = Ctx_k := {c : 穴の深さ n−k、穴以外の全葉の深さ n}。
- 証明：c[t] ∈ L_n、穴の深さ d とすると t の葉の深さ = d + (t 内の深さ) = n、よって t は (n−d)-平衡。逆に t が k-平衡、c ∈ Ctx_k なら c[t] の全葉の深さ n。したがって D(t) = Ctx_k は k のみで決まる。
- よって D(t)∩D(u) ≠ ∅ ⇒ 同じ k ⇒ D(t)=D(u)。h と無関係に成立 ⇒ 全ての h について L_n ∈ 𝒞_h^reg。

### Lemma C3（フィルタ）L ∈ 𝒞_h、F ⊆ carrier ⇒ L ∩ h^{-1}(F) ∈ 𝒞_h。
D_{L∩h⁻¹F}(t) = {c ∈ D_L(t) : h_c(h(t)) ∈ F}、filter は t に h(t) を通してのみ依存。h(t)=h(u) で共通文脈を持てば L でも共通、D_L 一致、filter 一致。∎ 正規性：交わりは正規。
L_n^- = L_n ∩ h_∧^{-1}(0)（b_n は唯一の型1）⇒ L_n^- ∈ 𝒞_{h_∧}^reg。

### Theorem C（下界）
(a) 任意の set-driven operator B が L_n と L_n^- の両方に特徴標本を持つ（特に 𝒞_{h_∧}^reg 全体で持つ）なら、L_n の任意の特徴標本 K は b_n を含み ||K|| ≥ 2^{n+1}−1。
証明：K ⊆ L_n^- と仮定。K^- を L_n^- の特徴標本とし S := K ∪ K^-。K ⊆ S ⊆ L_n かつ K^- ⊆ S ⊆ L_n^-。L(B(S)) = L_n = L_n^- となり矛盾。∎（B の単調性・健全性は不要。）
(b) 任意の learner M（set-driven でなくてよい）が L_n と L_n^- を TxtEx 同定するなら、M の L_n に対する任意の locking sequence σ（content(σ) ⊆ L_n、M(σ) は L_n の文法、content(τ) ⊆ L_n なら M(στ)=M(σ)）は b_n を含む。
証明：content(σ) ⊆ L_n^- とする。T を L_n^- の text とすると σT も L_n^- の text。M は σT 上で最終的に L_n^- の文法を出すが、locking により M(σ T[k]) = M(σ)（L_n の文法）。L_n ≠ L_n^- で矛盾。∎
（Blum–Blum により TxtEx learner には locking sequence が存在する。）
(c) 定量：||G_n||, ||G_n^-|| = O(n)、θ = n+1、observer と signature は n に依存しない。下界は**展開ノード総数**の下界。標本個数の下界ではない（{b_n} ∪ 少数でよい可能性）。DAG 圧縮では b_n は n+1 ノードなので圧縮入力の下界は主張しない。学習時間の下界も主張しない。

### Proposition C4（同サイズ分離）
L_n^- ∉ 𝒞_{h_⊕}（n ≥ 2）：t = b_{n−1}、u = g^{n−1}(a)、h_⊕(t) = 0（b の葉が 2^{n−1} 個、偶数）、h_⊕(u) = 0。共通文脈 f(□, g^{n−1}(a)) ∈ D(t)∩D(u)（どちらも b_n でない）。f(□, b_{n−1}) ∈ D(u) ∖ D(t)。
一方 h_⊕ は affine なので Corollary B4 により 𝒞_{h_⊕}^reg の全言語・全文法 G で ||K|| = O(||G||³(θ+1))。L_n 自体は両クラスに属し、h_⊕ 側では多項式の特徴標本を持つ。
→ 同じ signature、同じ 2 元 carrier、到達可能型数も同じ（{0,1}）で、学習データ量が多項式 vs 指数に分かれる。指数側の原因は f^𝒜 = ∧ の非 affine 性。
計算確認 E3：n=2,3 で L_n^- が h_⊕-代入可能でないことを全列挙で確認。

## 02-v3 との関係
- 論法は 02-v3 Prop. rare-type（L∖m）の木版。
- 新しい点：木の分岐により、型 1 の葉記号が 1 つ（b）だけの U₁ 型 observer で指数下界。02-v3 Theorem B（文字列：型 1 の文字がちょうど 1 つなら多項式）は木へ移送されない。
- 文字列の指数族（3 文字倍増）では thickness 2n+1 の文法が必要だったが、ここでは L_n 自体が型なし代入可能で、文法は非常に単純。

## 未解決（C5）
- 他の 7 個の非 affine 二項演算について、学習データ下界（代表長でなく）を一般 signature で示すこと。ガジェットが文脈を共有して代入可能性を壊す可能性があり、本ラウンドでは未証明。
- 学習時間の下界、標本個数の下界、DAG 入力。


## Round 1c（2026-12-05 23:00 JST）：unary 記号なしでの下界（本文 §5.2）
- Σ' = {a,b,f}、h_∧（a↦0, b↦1, f=∧）。M_0 = {b}、I_k = {f(u,v) : u,v ∈ M_{k−1}}、M_k = {f(x,b) : x ∈ I_k} ∪ {f(u,a) : u ∈ M_{k−1}}。β_k = f(f(β_{k−1},β_{k−1}),b)、|β_k| = 2^{k+2}−3。
- 鍵（Lemma 5.8）：{a}, M_k, I_k が互いに素なので、妥当な文脈の穴の「役割」（lev_k / inn_k / mrk_a / mrk_b）が根からの走査で一意に決まり、c[s] ∈ M_n ⇔ s ∈ F(役割)。各木の役割集合は {lev_0, mrk_b}（b）、{mrk_a}（a）、{lev_k}、{inn_k} のどれか。共通文脈を持てば役割集合が一致 → D 一致。したがって M_n は**型なしで**代入可能。
- 素朴なパディング（f(x,a)）が失敗した理由は「パディングとレベル木が同じ位置に入る」ことで、marker（level ノードの第2子は常に葉 a か b）がそれを分離する。
- 文法 H_n（2n+3 非終端、3n+3 規則）、H_n^-（4n 非終端、7n−3 規則）、θ = 4n−1、n ≥ 2。
- h_⊕ では M_k の全ての木の値が 1。M_n^- ∉ 𝒞_{h⊕}（n≥2）：β_{n−1} と f(⋯f(b,a)⋯,a) が f(□,a) を共有、f(f(□,β_{n−1}),b) で区別。
- 帰結（Cor 5.10）：Prop 3.1 と**同じ署名・同じ 2 つの observer** が代表長だけでなく学習データでも分離する。
- ∨ は文字 a,b の交換と値の否定で ∧ に帰着。
- 計算：n ≤ 4 全列挙（\|M_4\| = 1806）、学習器による再構成、n ≤ 12 の θ, τ 閉形式。


## Round 1d（2026-12-05 23:40 JST）：{a,b,f} 上の 2 元 observer の学習データ二分法（本文 §5.3）
- 役割補題（Lem 5.11）：(D)+(R) ⇒ 代入可能。証明：(D) で各木の非終端 ν(t) が一意。文脈の穴の非終端は根から一意に決まる（同じ左辺・記号で穴以外の位置が一致する規則は (R) により一つ）。共通文脈 ⇒ ν 一致 ⇒ D 一致。
- 対称性：文字交換＋値否定 (α,β,γ)↦(¬α,¬β,¬γ)、鏡映 (α,β,γ)↦(β,α,γ)。軌道 {000,111}, {001,110}, {010,011,100,101}。
- 基本族（A_0→b, P→a, 開始 A_n）：
  - x∧y：C_k→f(A_{k−1},A_{k−1})、A_k→f(C_k,A_0) | f(A_{k−1},P)。θ = 4n−1。
  - ¬(x∧y)：C_k→f(A_{k−1},A_{k−1})、E_k→f(A_{k−1},P)、A_k→f(C_k,A_0) | f(A_0,E_k)。θ = max(4n+1, 8n−5)。
  - x∧¬y：N_k→f(A_0,A_{k−1})、A_k→f(A_{k−1},N_k) | f(P,A_{k−1})。θ = 2n+1。
  - いずれも分岐ガジェット Γ の値 = h(u)∧h(v)、パディング Π の値 = 0 → 値1の木は β_n のみ、|β_n| = 2^{n+2}−3。
- 帰結：Corollary 5.13（4 条件の同値）。

---

<!-- file: research/round1/06_ALGEBRAIC_BOUNDARY_AND_SIGMA.md -->
# 06 — Part D：代数的境界と Σ 文法への移送（Round 1, 2026-12-05）

## 選んだ問題と理由
D1（固定 observer の代表短縮性の分類）の最小標的「2 元代数」を選んだ。理由：A3 の線形群 observer 上界と AND 型ガジェットで、代表長については完全な二分法まで到達できる見込みが立ったため。D2（非可換群の一般項）と D3（Σ 文法）は記録のみ。

## 得られた結果（証明済み、本文 Theorem 3.9 = Theorem D）
- 2 元 Σ 代数（h 全射）：全演算 affine ⇒ P（τ ≤ θ + μ(1+(r−1)θ)）、非 affine 演算あり ⇒ E（O(n) サイズ、θ = O(1)、τ ≥ 2^n）。
- 署名は任意（固定）。非 affine の k 項演算は二階差分で二項の非 affine 制限を取り出す。
- **代表長レベルの完全分類**。学習データレベルでは AND（＋定数 unary g）のみ。

## 未解決として明確化したこと
### D-open-1：パディング記号への依存 → **Round 1c で解決**（marker 族、本文 Thm 5.9。05 の追記参照）。以下は Round 1 時点の記録
Theorem C は unary 記号 g（g^𝒜 ≡ 0）でレベルを短く埋めている。Σ = {a,b,f}（unary なし）と h_∧ では：
- 全葉が深さ n の言語は θ が指数になり使えない。
- g(x) の代わりに f(x,a) でパディングする族 A₀→a|b、A_i→f(A_{i−1},a)|f(A_{i−1},A_{i−1}) は、a（パディング位置と level-0 位置の両方に入る）と f(a,a)（level-1）がパディング位置の文脈を共有し、D(a) ≠ D(f(a,a)) なので h_∧-代入可能でない（手計算；本ラウンドでは未実装）。
- 問：Σ={a,b,f}、h_∧ のクラスは**多項式データ**か？ 02-v3 Theorem B（文字列、型1の文字が1つなら多項式）の木版が成立するかどうかに相当。成立すれば「木でも署名次第で境界が動く」という精密な結果になり、不成立なら別の代入可能族が必要。
### D-open-2：非 affine 一般の学習データ下界（本文 Open Problem 7.1）
### D-open-3：群上の非線形項（交換子等）。E2d の素朴な族では線形成長。群の方程式可解性の計算量（冪零 vs 非冪零）との関連を予想するが、文献未確認なので本文では問いとしてのみ記載。
### D-open-4：κ−1 の最適性、非可換群の順序付き Davenport 定数。

## D3：Σ 文法への移送条件（表）
| 証明で使った仮定 | 木（RTG）での根拠 | 一般 Σ 文法での注意 |
|---|---|---|
| 子は独立に導出 | RTG の定義 | 線形（非コピー）演算なら保たれる。コピー演算では一つの部分構造を二箇所で変えることになり Lemma A1 が崩れる |
| 展開サイズの加法性 \|c[t]\| = \|c\|+\|t\| | ノード数 | yield サイズが導出サイズの多項式（Yoshinaka Assumption 4）でも、置換によるサイズの単調減少は別途必要 |
| 1-hole 文脈の輸送 h(c[t]) = h_c(h(t)) | 準同型 | 多ソート observer なら各ソートで同様。削除演算（非線形）では「値が変わらない置換」でサイズが減ることは保たれるが、文脈共有の定義が変わる |
| 多穴文脈の語表示（Lemma A1） | 各穴一回 | 線形演算・各引数一回が必要 |
| path 上の (非終端, 型) 反復除去 | 置換で導出が保たれる | Σ 文法でも同様（非終端の置換） |
- 結論：本ラウンドでは Σ 文法全体への定理は**主張しない**。本文 Open Problem 7.3 として記録。

## Round 1c 後の最重要の未解決
- 一般 marker 補題：任意の線形 2-文脈 Γ（f(f(□₁,□₂),b) の代わり）と marker 葉について、役割が一意になる十分条件。これが得られれば非 affine 2 元演算すべてで学習データ下界 → 2 元 observer の**学習データ二分法**（本文 Open Problem 7.1）。
- 注意：NAND 型（α=β≠γ）では S(u) = f(f(u,a),b) のような 2 段の形を使うと、内側ノード f(x,□) の第2子が「marker a」と「level 木」の両方になり得て、素朴には役割が衝突する（手計算）。形の設計が必要。

---

<!-- file: research/round1/07_COMPUTATIONAL_CHECKS.md -->
# 07 — 計算実験・反例探索（Round 1, 2026-12-05）

環境：Python 3（標準ライブラリのみ、任意精度整数、浮動小数なし）。乱数 seed = 20261205。
実行：`cd research/round1 && python3 -I tools/exp_representatives.py`、`python3 -I tools/exp_learning.py`（各 ~1 秒）。
出力：`results/*.stdout.txt`（実行時刻・Python 版・OS を末尾に記録）、`results/*.json`。

| ID | 目的 | 事前期待 | 実測 | 判定 |
|---|---|---|---|---|
| E1 | 型付き最小サイズ solver（Knuth 型の hypergraph 最短路）の正しさ | brute force と一致 | 300 個のランダム RTG × ランダム 2/3 元代数、756 対で不一致 0、代表木の値とサイズも検証 | ✔ |
| E2a | AND/XOR 閉形式 | 2^{n+1}−1 / 2n+1 | n=0..12 一致 | ✔ |
| E2b | Theorem A 上界 | 違反なし | Z2, Z3, Z4, Z2², Z5, Z6, S3（自己＋反自己準同型を全列挙）各 ~220 例、違反 0、τ/上界 最大 0.667 | 反例なし（証明の代わりではない） |
| E2c | Theorem D(2) ガジェット族 | τ ≥ 2^n | 非 affine 8 演算すべて n=1..10 で成立（n=10 で τ = 2047, 4093, 6139） | ✔ |
| E2d | S3 交換子（非線形）探索 | 不明 | 素朴な族で τ = 2n+1 | 情報のみ |
| E3 | L_n, L_n^- の代入可能性（2元版）| 成立 | n=0..3 全列挙（\|L_3\| = 1806）：L_n は型なし代入可能、L_n^- は h_∧-代入可能、L_n^- は n≥2 で h_⊕-代入可能でない | ✔ |
| E3' | 依頼書 3 元族 | h3-代入可能 | n=0..3 で成立、型なしでは n≥1 で不成立 | ✔ |
| E3'' | 元の AND/XOR 族の言語 | 不明 | n=1..3 で AND・XOR とも代入可能でない（証拠対 (a, f(a,a))、一般 n の文脈 c_n も検証 n=1..4） | 原稿の注意を確認 |
| E4 | B_h と K(G,h) | L(B(K)) = L | L_n, L_n^-（n≤3、有限性判定＋全列挙）、ランダム上集合 5 個も一致。(K∖{b_n}) ∪ K^- からは L_n^- が出る | ✔ |
| E4b | 無限言語 h^{-1}(F)（affine Z2/Z3/Z4） | 一致 | 12/12 で部分集合構成による厳密等価 | ✔ |

## 有限言語での全文脈検査の正当性
有限 L では D_L(t) ≠ ∅ ⇔ t は L のある木の部分木。D_L(t) はその出現の文脈全体なので、L の全木の全出現（部分木, 文脈）を列挙すれば D_L は正確に得られる。代入可能性の条件は D_L(t)∩D_L(u) ≠ ∅ の対だけを見ればよいので、(文脈, 型) でグループ化して同一グループ内で D を比較すれば全条件を検査したことになる。**無限言語には適用していない。**

## 独立検証
- E1 は solver と brute-force enumeration（別アルゴリズム）の照合。
- E4b は学習器と、目標を決定的に認識する別の部分集合構成との照合。
- それ以外の独立実装は未作成。

## Round 1b 追加（tools/exp_round1b.py, results/exp_round1b.*）
| ID | 目的 | 実測 | 判定 |
|---|---|---|---|
| E5 | Prop 3.8（巡回 Z_q 族） | 互いに素な 2≤q≤7, 1≤m≤8 の 31 組で θ=m, μ=τ=mq | ✔ |
| E6 | Remark 5.6(i) f(x,a) パディング | n=1 は代入可能、n=2,3 で違反（a と f(a,a)）。本文の証拠文脈も個別に検証 | ✔ |
| E7 | Remark 5.6(ii) b 葉深さ n | サイズ ≤9 の切片で違反多数（切片は D を過小評価しうるので、本文の証拠は無限言語で手計算により確認し、個別にも検証） | ✔ |

| E8 | marker 族 M_n（Lem 5.7, 5.8） | n=1..4 全列挙：M_n 型なし代入可能、M_n^- h_∧-代入可能、M_n^- h_⊕-代入可能でない（n≥2）、B_h による再構成（M_n, M_n^-）、n=5..12 で θ=4n−1・τ=2^{n+2}−3 | ✔ |
| E9 | 役割補題（Lem 5.11） | (D),(R) を満たすランダム非巡回 RTG 723 個、全て型なし代入可能 | 反例なし |
| E10 | Thm 5.12 の 8 族 | 全 8 非 affine 演算：(D),(R)、L(G_n) と L^- の代入可能性（n≤4 全列挙、各 \|L\|=1806）、稀値木が唯一でサイズ 2^{n+2}−3、θ≤8n（n≤10） | ✔ |

---

<!-- file: research/round1/08_ADVERSARIAL_REVIEW.md -->
# 08 — 自己による敵対的査読（Round 1, 2026-12-05）

注意：これは同一セッション内の**自己査読**であり、外部の独立査読ではない。

| # | 項目 | 判定 | 重大度 | 該当箇所 | 修正・状態 |
|---|---|---|---|---|---|
| 1 | 型付き代入可能性の量化（全 ground terms） | OK | — | Def. 2.1, Lemma 5.2 | 定義は全木に量化。Lemma 5.2(1) は D(t) が「空か k のみに依存」を示し、全木を扱っている。|
| 2 | 共通文脈と全分布一致の混同 | OK | — | Thm 4.2 (1) | ~ は共通文脈、≡ の各類で D が一致することを代入可能性から導出。|
| 3 | 目標文法の情報を学習器に与えていないか | OK | — | Def. 4.1, Rem. 4.6 | B_h は S と固定 h のみ。G は特徴標本の存在証明にのみ使用と明記。|
| 4 | θ が通常厚さか | OK | — | Thm 5.3 | θ(G_n) = n+1 は型なし最短木 g^i(a)。τ は別記。|
| 5 | productive / reduced のすり替え | **修正済** | 中 | Lemma 5.1(2) | 初稿で G_n^- に到達不能な A_n を含めて「reduced」と書いていた → A_n を除き、非終端 2n+1・規則 5n+1 に訂正。上界定理は「全非終端 productive」だけを仮定し、到達可能性は trim で処理。|
| 6 | 代表最小化・tie-break・反鎖・共役移送 | OK | — | Thm 3.6, Lem 3.3–3.5 | tie-break を不要にした新証明。非可換では「語順で連続するブロック」に限定していることを本文に明記。Lemma 3.4 の帰納法を再点検（P_0 = g_0、最後に g_s）。|
| 7 | アクセス文脈の兄弟サイズ・規則数・複数開始型・nullary | OK | — | Thm 4.4 | \|c_x\| ≤ ℓ(1+(r−1)τ)、P' ≤ Σ q^{arity}（nullary は q^0 = 1）、開始状態は c_x = □ で r_x ∈ K。|
| 8 | set-driven 下界での両目標のクラス所属・特徴標本の仮定 | OK | — | Thm 5.3(1) | 「両方に特徴標本を持つ」を仮定として明示。L_n, L_n^- ∈ 𝒞_{h∧}^reg は Lemma 5.2。|
| 9 | 下界の測度 | OK | — | Thm 5.3 後の段落 | 展開ノード総数。個数・時間・DAG は主張しないと明記。|
| 10 | 固定 observer と一様計算量の混同 | OK | 低 | Cor 4.5, §6 | q^r が一様には指数であることを Limitations に明記。|
| 11 | 既知の直接特殊化を新規と誤認していないか | 注意 | 中 | §1, §6 | B は Yoshinaka 2015 Thm 1/Lemma 3 の特殊化と明記。C の論法は 02-v3 rare-type の木版と明記。A の path 部分は標準 pumping、零和は標準。新規性の主張は「我々の知る限り」に限定し priority claim なし。|
| 12 | 最大の独自の数学的貢献を一つで言えるか | 弱 | 中 | — | 「同じ 2 元 carrier・同じ署名で、演算が affine か否かで代表長も学習データも多項式/指数に分かれる」＋「代表長では 2 元代数の完全二分法」。数学的深さは TCS #1 より浅い。|
| 13 | Prop 3.1 後の注意（AND/XOR 族は代入可能でない）の証拠 | **修正済** | 中 | Prop 3.1 後 | 初稿の文脈 f(□,b) は n ≥ 2 では誤り（f(a,b) ∉ L(G_n)）→ 一般の n で正しい文脈 c_n に差し替え、n=1..4 で計算確認。|
| 14 | 3 元族の Remark の主張 | **修正済** | 低 | Rem. 5.5 | 「型なしで代入可能でない」の証拠（a と b、文脈 g^n(□)）を追記。|
| 15 | Theorem D(2) のガジェットで unit rule が出ないか、θ = O(1) か | OK | 低 | Thm 3.9 証明 | A_i → γ_c は γ_c の最上規則の複製で書く、と明記。|
| 16 | Theorem D(1) は「affine over Z2」で carrier の 0/1 の取り方に依存しないか | OK | — | Thm 3.9 証明 | 平行移動で affine 性は不変。|
| 17 | 群 G と文法 G の記号衝突 | **修正済** | 低 | §3.2 | 群を 𝔾 に改名。|
| 18 | Lemma 5.2(1) の「D(t) が k のみに依存」 | OK | — | | c の穴の深さ n−k と他の葉の深さ n で特徴付け。|
| 19 | Remark 4.6（保守的 learner の TxtEx） | OK（簡潔） | 低 | | 証明は短いが標準的。|
| 20 | Theorem C は unary パディング g に依存 | 限界 | 中 | §5 | 06 D-open-1 に記録。Σ={a,b,f} のみでの下界は未解決（単純な f(x,a) パディングは代入可能性を壊す）。本文 Open Problem 7.1 の文言に含まれる。|

## 未修復の致命的問題
なし（自己査読の範囲で）。

## 残る弱点
- 新規性：文献監査は検索ベース（Yoshinaka 2015 は要約経由、Clark–Eyraud・Kasprzik–Yoshinaka は要旨のみ）。木の型付き代表に零和を使う先行研究が存在する可能性は残る。
- 深さ：個々の証明は短い。論文の価値は「同一 carrier での分離」と「2 元二分法」の組み合わせに依存。

---

<!-- file: research/round1/09_FINAL_VERDICT.md -->
# 09 — 最終判定（Round 1, 2026-12-05）

## 判定：**CONDITIONAL GO**（独立論文として。旗艦（TCS #1 級）としては未達）

### 評価（主観的研究評価、成功確率ではない）
- **実績 62 / 100**
  - 数学的正しさ・完全性 26/30：A, B, C, D すべて完全な証明つきで本文掲載、計算で反証を試み反例なし。自己査読で 3 箇所の記述ミスを修正（定理の誤りはなし）。外部査読なし。
  - 先行研究からの独立性 10/25：B は Yoshinaka 2015 の特殊化、C の論法は自身の 02-v3 rare-type の木版、A の path/零和は標準技法。新しいのは非可換線形語への拡張、2 元二分法、AND observer の木特有の族。文献監査は不完全。
  - 定理の一般性と深さ 10/20：証明はいずれも短い。2 元代数での完全な代表長二分法は一般性がある。
  - 定量的分布学習への貢献 9/15：同一 carrier・同一署名での「affine なら多項式／∧ なら学習者一般で指数」の分離は明確。
  - 再現性・原稿完成度 7/10：10 頁、コンパイル済み、実験コード再現可。GitHub push は不可（回収物で提供）。
- **潜在 65 / 100**：学習データ版の 2 元二分法（Open 7.1）と署名依存性（06 D-open-1）が解ければ、文字列の 02-v3 に対応する「木の分類定理」となる。
- **継続 60 / 100**

### 論文として独立に残す価値
正しい定理の集合として短報（例：言語・学習理論系の会議 / 短い論文）相当の価値はある。現状では TCS #1 と同等の深さを主張しない。

### 次の具体的な命題（二つに絞る）
1. **データ二分法（2 元）**：2 元 Σ 代数 𝒜（h 全射）について、全演算 affine ⇔ 𝒞_h^reg の全目標が多項式特徴データ。非 affine 側で、署名に依存しない学習者一般の指数下界を構成できるか。
2. **署名依存性**：Σ = {a,b,f}（unary なし）、h_∧ のクラスは多項式特徴データか（02-v3 Theorem B の木版）。Yes なら「木の境界は署名に依存する」、No なら 1 の構成に直結。


## Round 1c 後の再評価（2026-12-05 23:00 JST）
判定は **CONDITIONAL GO** のまま。ただし前回の「次の命題 2（署名依存性）」は否定的に解決し、AND/XOR の分離が同じ署名 {a,b,f} で学習データにも及ぶことを証明した（Thm 5.9, Cor 5.10）。
- 実績 66（一般性・深さ 10→12、定量的貢献 9→11。他は不変）
- 潜在 68、継続 65
- 次の命題（一つに絞る）：**2 元 observer の学習データ二分法**（一般 marker 補題）。成立すれば「代表長と学習データの両方で、2 元 observer は affine ⇔ 多項式」という分類定理になり、論文の中心定理として十分。


## Round 1d 後の再評価（2026-12-05 23:40 JST）
- 前回の「次の命題」（2 元 observer の学習データ二分法）を署名 {a,b,f} について**証明**（Thm 5.12, Cor 5.13）。役割補題（Lem 5.11）で下界族の代入可能性が統一的に示せるようになった。
- 判定：**GO（独立論文として）**。中心定理パッケージは「2 元 observer で affine ⇔ 代表長多項式 ⇔ 学習データ多項式（{a,b,f}）」＋「線形群 observer の上界（非可換まで）」。TCS #1 との比較では、深さは同等以下だが、結果は分類定理の形をとり完結している。外部査読は未実施。
- 実績 72（正しさ 26、独立性 12、一般性・深さ 15、定量的貢献 12、再現性・原稿 7）、潜在 72、継続 70。
- 残る急所：(1) 任意署名への拡張（Open 7.1）、(2) 3 元以上で「代表長多項式 ⇔ データ多項式」が成り立つか。

---

<!-- file: research/round1/THEOREM_LEDGER.md -->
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
| RL | **役割補題**：(D) 規則の右辺が相異なる、(R) 同じ左辺・記号の二規則は2箇所以上で異なる ⇒ L(G) は代入可能 | proved | Lem 5.11 | exp_role_lemma（723 文法、反例 0） | 0-可逆木言語との関係の可能性（López et al. 2004 未精読） | ✔ |
| DD | **Theorem 5.12（データ二分法、Σ'={a,b,f}）**：h(a)≠h(b) の 2 元 observer で、f affine ⇒ 多項式データ、非 affine ⇒ 規則 ≤4n+2・θ≤8n の族で学習者一般に 2^{n+2}−3 | proved | Thm 5.12 | exp_dichotomy（8 演算、n≤4 全列挙、n≤10 θ） | P | ✔ |
| DDc | **Corollary 5.13**：(i) affine ⇔ (ii) 代表長多項式 ⇔ (iii) B_h が多項式特徴標本 ⇔ (iv) ある set-driven operator が多項式特徴標本 | proved | Cor 5.13 | — | P | ✔ |
| O1'' | 任意署名・3 元以上への拡張 | open | — | — | ? | Open 7.1 |
旧 O1'（非 affine 2 元のデータ下界）は Σ'={a,b,f} について解決。

---

<!-- file: research/round1/VERIFICATION.md -->
# VERIFICATION — 論文10 Round 1（2026-12-05 実測）

## Git
- リモート：`https://github.com/growupkuriyama-hub/Papers.git`
- 基点（`git ls-remote` 実測）：`refs/heads/main` = `5650967c931528ff4e1b2e71df46ddaf807884fc`
- 作業ブランチ：`10/claude-research-round1-2026-12-05`（ローカル）。リモートには**存在しない**。
- push：`git push -u origin 10/claude-research-round1-2026-12-05` → `403`（"growupkuriyama-hub/Papers is not in this session's authorized repository set"）。push 用アクセスの付与要求も環境の権限判定で拒否。再試行・迂回なし。
- 論文10以外の変更：`git diff --name-only <base> HEAD` で論文10ディレクトリ外のファイルは **0 件**。

## Bundle 往復検証（VERIFICATION.md をコミットする直前の HEAD `307a4d0` で実施）
1. `git bundle create pre.bundle 10/claude-research-round1-2026-12-05 ^5650967…`（基点を前提とする incremental bundle）
2. `git bundle verify` → OK（前提コミット 5650967 を表示）。
3. 新規 clone（基点を含む）へ `git fetch pre.bundle <branch>:refs/heads/verify` → fetched HEAD = local HEAD = `307a4d0bf3b8aa095a1afda6c59592d9fb1788d8`、tree 一致。
4. 復元 clone で `python3 -I tools/exp_representatives.py` → 保存済み出力と**完全一致**。
5. 復元 clone で `python3 -I tools/exp_learning.py` → 全判定（True/False、サイズ、個数）一致。差分は (i) 実行時間、(ii) E3'' で最初に表示される違反ペアの選択（Python の set 反復順が hash ランダム化に依存）のみ。違反の有無は同一。
6. 復元 clone で `latexmk -pdf` → 成功、10 頁。

## 最終アーカイブ
最終 bundle（本ファイルのコミットを含む）と ZIP のハッシュは自己参照を避けるため**アーカイブ外の最終報告**に記載する。最終 bundle についても同じ往復検証（verify、fetch、HEAD/tree 一致）を行い、結果を最終報告に記す。

## LaTeX
- `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`：成功。10 頁。未定義参照・引用なし。Overfull hbox 3 件（11.2pt, 3.2pt, 9.9pt）。bibtex 不使用（thebibliography 埋め込み）。
- ビルド中間ファイルは `.gitignore` 済み。`main.pdf` はリポジトリの慣例（他論文も main.pdf をコミット）に従いコミット。

---

# 付録：改訂原稿 main.tex（全文）

```latex
\documentclass[11pt]{article}
\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{array}
\usepackage{hyperref}

\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{example}[theorem]{Example}
\newtheorem{problem}[theorem]{Open Problem}

\newcommand{\A}{\mathcal A}
\newcommand{\B}{\mathcal B}
\newcommand{\C}{\mathcal C}
\newcommand{\T}{T_\Sigma}
\newcommand{\D}{\mathrm D}
\newcommand{\hole}{\square}
\newcommand{\Sub}{\mathrm{Sub}}
\newcommand{\size}[1]{|#1|}
\newcommand{\nrm}[1]{\|#1\|}

\title{Polynomial and Exponential Witness Bounds for Tree Grammars\\
under Finite-Algebra Typing}
\author{Takayuki Kuriyama}
\date{Research draft --- December 5, 2026}

\begin{document}
\maketitle
\begin{center}
\small Working draft (round~1). Novelty relative to the literature is not
yet fully audited. The disclosure of AI assistance will be fixed according
to the policy of the eventual venue.
\end{center}

\begin{abstract}
We study positive-data distributional learning of regular tree languages
when substitutability is required only between subtrees that have the same
value under a fixed homomorphism $h$ into a finite $\Sigma$-algebra (a
\emph{finite observer}). We measure the total number of nodes of a
characteristic sample. We prove four groups of results. (i) If every operation of
the observer is a \emph{linear word operation} over a finite group (each
argument occurs once, under an endomorphism or anti-endomorphism, between
constants; over an abelian group these are exactly the affine maps), then
every typed representative is polynomial in the size of the grammar and its
untyped thickness $\theta$. The proof uses ordered zero-product blocks
(Davenport-constant arguments in the abelian case) on antichains of a
minimal derivation. (ii) A set-driven reconstruction operator, defined from
the observer alone, is sound and monotone on the typed-substitutable class
and has characteristic samples of total size at most
$(N+P')N(1+r\tau)$, where $N$ and $P'$ count the states and rules of the
typed refinement and $\tau$ is the typed thickness; for linear group
observers this is $O(\nrm G^3(\theta+1))$ at fixed signature and observer.
(iii) For the two-element observer with $f^{\A}=\land$ there are targets
with grammars of size $O(n)$ and $\theta=n+1$ for which every characteristic
sample of every set-driven learner with characteristic samples on the
class, and every locking sequence of every learner that identifies the
class, contains a tree with $2^{n+1}-1$ nodes. Replacing $\land$ by
$\oplus$ on the same carrier and signature gives polynomial data. (iv) For
two-element observers we obtain dichotomies: typed representatives are
polynomial iff all operations are affine over $\mathbb Z_2$, and over the
signature $\{a,b,f\}$ with one binary symbol the same holds for
characteristic data, for every learner. The lower bounds come from
bottom-up deterministic grammars satisfying a backward condition on rules
(a role lemma), which makes the target languages substitutable outright.
\end{abstract}

\section{Introduction}

Distributional learning reconstructs a grammar from positive data by
identifying substructures that occur in a common context. For substitutable
context-free languages Clark and Eyraud gave a polynomial characteristic set
\cite{ClarkEyraud2007}; Yoshinaka formulated the method for general
$\Sigma$-grammars, where substitutable languages are identifiable in the
limit from positive data \cite[Theorem~1]{Yoshinaka2015}, and Kasprzik and
Yoshinaka adapted it to simple context-free tree grammars
\cite{KasprzikYoshinaka2011}. These results are qualitative in our sense:
they show that a characteristic set exists and has polynomially many
elements, but they do not separate the \emph{size} of the data from the
algebraic structure that controls which substructures may be compared.

Companion work \cite{KuriyamaTCS1,KuriyamaClass} studies strings typed by a
fixed finite semigroup: substitutability is required only between factors of
equal type, and at the level of pseudovarieties, the total length of characteristic samples
is polynomial in the size and thickness of every reduced grammar exactly for
typings into local groups, while individual typings show a finer,
combinatorial boundary.
The present paper begins the corresponding theory for ranked trees and
finite $\Sigma$-algebras. Trees introduce a feature absent from strings:
branching. A typed representative may have to fix the values of many
independent subtrees at once, and the observer's operations decide whether
those values can be traded against one another.

\paragraph{Contributions.}
All results concern regular tree grammars (RTGs), expanded node counts, and
a fixed finite observer.
\begin{enumerate}
\item \emph{Representatives} (Section~\ref{sec:rep}). For linear group
observers the typed thickness satisfies
$\tau\le\theta+(\kappa-1)\mu(1+(r-1)\theta)$, where $\mu\le mq$ is the
number of realized typed pairs, $r$ the maximal arity, and $\kappa$ is the
Davenport constant of the group in the abelian case and its order in
general (Theorem~\ref{thm:A}). For two-element observers we obtain a
dichotomy: polynomial if every operation is affine over $\mathbb Z_2$, and
an explicit exponential family otherwise (Theorem~\ref{thm:D}).
\item \emph{Transfer to data} (Section~\ref{sec:learn}). A typed version of
the substitutable-language learner is sound and monotone; characteristic
samples built from the typed refinement of any grammar have total size
$\le(N+P')N(1+r\tau)$ (Theorem~\ref{thm:charsample}). This part is close to
a direct specialization of \cite{Yoshinaka2015}; we include it to make the
quantitative transfer self-contained.
\item \emph{A learner-independent exponential lower bound}
(Section~\ref{sec:lower}). For the observer $(\{0,1\},\land)$ with a
constant unary symbol, the language of trees whose leaves all lie at depth
$n$, and the same language minus the all-$b$ complete binary tree, are both
in the class; every characteristic sample (for every set-driven learner
with characteristic samples for both) and every locking sequence (for every
learner identifying both) contains that tree (Theorem~\ref{thm:C}). The
argument is the tree version of the rare-type argument of
\cite{KuriyamaClass}; what is new is the family, which needs only one
leaf letter of the identity type, a situation that is polynomial for
strings \cite[Theorem~B]{KuriyamaClass}. A second family, in which marker
leaves give every position a unique role, removes the unary symbol
(Theorem~\ref{thm:C2}), so the observers $\land$ and $\oplus$ on
$\{a,b,f\}$ separate characteristic data as well as representatives.
\item \emph{A dichotomy for characteristic data} (Section~\ref{subsec:dichotomy}).
A role lemma (Lemma~\ref{lem:role}) shows that every bottom-up deterministic
RTG in which two rules with the same left-hand side and symbol differ in at
least two argument positions generates a substitutable language. With it we
build, for each of the eight non-affine binary operations, a family of
compact grammars with a unique exponentially large rare tree. For the
signature $\{a,b,f\}$ and two-element observers this yields: polynomial
characteristic data, for some learner, iff polynomial typed
representatives iff $f^{\A}$ is affine (Corollary~\ref{cor:dichotomy}).
\end{enumerate}
Table~\ref{tab:summary} summarizes the results. We do not claim any result
for nonlinear tree grammars, for general $\Sigma$-grammars, or for
compressed inputs.

\begin{table}[t]
\centering\small
\begin{tabular}{>{\raggedright\arraybackslash}p{0.25\textwidth}>{\raggedright\arraybackslash}p{0.33\textwidth}>{\raggedright\arraybackslash}p{0.33\textwidth}}
\hline
Observer & Typed representatives $\tau$ & Characteristic data $\nrm K$\\
\hline
any finite algebra &
$\le\sum_{i<\mu}r^i$ (Remark~\ref{rem:A}) &
$\le(N+P')N(1+r\tau)$ (Theorem~\ref{thm:charsample})\\
linear group observer (e.g.\ affine) &
$\le\theta+(\kappa-1)\mu(1+(r-1)\theta)$ (Theorem~\ref{thm:A}); $\mu$ is
needed (Proposition~\ref{prop:tight}) &
$O(\nrm G^3(\theta+1))$ (Corollary~\ref{cor:linear})\\
two elements, all operations affine &
polynomial (Theorem~\ref{thm:D}) &
polynomial (Corollary~\ref{cor:linear})\\
two elements, some operation not affine &
exponential family (Theorem~\ref{thm:D}) &
exponential for every learner over $\{a,b,f\}$
(Theorem~\ref{thm:dichotomy}) and for $\land$ with a unary symbol
(Theorem~\ref{thm:C}); open for general signatures
(Problem~\ref{prob:data})\\
\hline
\end{tabular}
\caption{Summary. Sizes are expanded node counts; $\theta$ and $\nrm G$ are
those of an arbitrary presentation of the target; signature and observer are
fixed.}\label{tab:summary}
\end{table}

\section{Preliminaries}\label{sec:prelim}

\paragraph{Trees and contexts.}
$\Sigma$ is a finite ranked alphabet, $\Sigma_k$ its symbols of arity $k$,
and $\T$ the set of ground terms (trees). $\size t$ is the number of nodes
of $t$. The depth of a node is the number of edges from the root. A
\emph{context} is a term over $\Sigma\cup\{\hole\}$ with exactly one
occurrence of the nullary symbol $\hole$; the identity context $\hole$ is
allowed. $c[t]$ is the result of replacing $\hole$ by $t$, and $\size c$
counts the nodes of $c$ other than $\hole$, so $\size{c[t]}=\size c+\size t$.
An \emph{$s$-context} has $s$ distinct holes $\hole_1,\dots,\hole_s$, each
occurring exactly once. Under a prefix encoding with one token per symbol the
token length of a tree equals its node count.

\paragraph{Finite observers.}
A finite $\Sigma$-algebra $\A$ has a finite carrier $A$, $q:=\size A$, and
operations $f^{\A}:A^k\to A$ for $f\in\Sigma_k$. The unique homomorphism
$h:\T\to\A$ is the \emph{observer}. Each context $c$ induces a map
$h_c:A\to A$ with $h(c[t])=h_c(h(t))$ (induction on $c$); in particular
$h(t)=h(u)$ implies $h(c[t])=h(c[u])$. The observer is fixed and known to
the learner.

\paragraph{Regular tree grammars.}
An RTG $G=(N,\Sigma,R,S_0)$ has rules $A\to f(A_1,\dots,A_k)$ with
$f\in\Sigma_k$ ($k=0$ allowed) and one start symbol; there are no unit rules.
$L_G(A)$ is the set of trees derivable from $A$ (the $k$ children of a rule
are derived independently) and $L(G)=L_G(S_0)$. A nonterminal is
\emph{productive} if $L_G(A)\ne\emptyset$; $G$ is \emph{reduced} if every
nonterminal is productive and reachable from $S_0$. We write $m=\size N$,
$P=\size R$, $r$ for the maximal arity of a rule, and
$\nrm G=\sum_{\rho\in R}(1+\mathrm{arity}(\rho))$. When all nonterminals are
productive,
\[
\theta(G)=\max_{A\in N}\min_{t\in L_G(A)}\size t,
\qquad
\tau(G,h)=\max_{(A,p)\ \text{realized}}\ \min_{t\in L_G(A),\,h(t)=p}\size t,
\]
where $(A,p)$ is \emph{realized} if $h(t)=p$ for some $t\in L_G(A)$. Let
$\mu(G,h)\le mq$ be the number of realized pairs. Clearly $\theta\le\tau$.

\paragraph{Typed substitutability.}
For $L\subseteq\T$ and $t\in\T$ let $\D_L(t)=\{c:c[t]\in L\}$.

\begin{definition}
$L$ is \emph{$h$-substitutable} if for all $t,u\in\T$,
$h(t)=h(u)$ and $\D_L(t)\cap\D_L(u)\ne\emptyset$ imply $\D_L(t)=\D_L(u)$.
$\C_h$ is the class of such languages and $\C_h^{\mathrm{reg}}$ its regular
members.
\end{definition}

The condition quantifies over all ground trees, not over nonterminals of a
particular grammar; since $\D_L(t)\ne\emptyset$ exactly when $t$ is a
subtree of a tree of $L$, it suffices to quantify over such subtrees. With a
one-element observer this is the substitutability of
\cite{ClarkEyraud2007,Yoshinaka2015} for trees.

\begin{lemma}\label{lem:congruence}
If $\D_L(s_j)=\D_L(t_j)$ for $1\le j\le k$, then
$\D_L(f(s_1,\dots,s_k))=\D_L(f(t_1,\dots,t_k))$.
\end{lemma}
\begin{proof}
Replace one argument at a time. For every context $c$ and every $j$,
\[
c[f(t_1,\dots,t_{j-1},s_j,s_{j+1},\dots,s_k)]\in L
\iff
c[f(t_1,\dots,t_{j-1},t_j,s_{j+1},\dots,s_k)]\in L,
\]
by applying $\D_L(s_j)=\D_L(t_j)$ to the context
$c[f(t_1,\dots,t_{j-1},\hole,s_{j+1},\dots,s_k)]$.
\end{proof}

\paragraph{Learning model.}
A \emph{set-driven operator} $\B$ maps each finite $S\subseteq\T$ to an RTG
$\B(S)$ (possibly with several start symbols, which can be merged by a fresh
start symbol at most doubling the size). A finite $K\subseteq L$ is a
\emph{characteristic sample} for $\B$ and $L$ if $L(\B(S))=L$ for every
finite $S$ with $K\subseteq S\subseteq L$; this is the definition of the
companion papers. Its \emph{total size} is $\nrm K=\sum_{t\in K}\size t$,
which we distinguish from the cardinality $\#K$. Texts, TxtEx-identification
and locking sequences are as in \cite{Gold1967,BlumBlum1975}: a
\emph{locking sequence} of a learner $M$ for $L$ is a finite sequence
$\sigma$ of elements of $L$ such that $M(\sigma)$ is a grammar for $L$ and
$M(\sigma\gamma)=M(\sigma)$ for every finite sequence $\gamma$ of elements
of $L$. No membership queries, negative data or parse information are
given.

\section{Typed representatives}\label{sec:rep}

\subsection{An elementary separation}

\begin{proposition}\label{prop:andxor}
Let $\Sigma=\{a,b,f\}$ with $a,b$ nullary and $f$ binary, and
$G_n$: $A_0\to a\mid b$, $A_i\to a\mid f(A_{i-1},A_{i-1})$ $(1\le i\le n)$.
Then $\theta(G_n)=1$, and for the observers on $\{0,1\}$ with $a\mapsto0$,
$b\mapsto1$: $\tau(G_n,h)=2^{n+1}-1$ if $f^{\A}=\land$, and
$\tau(G_n,h)=2n+1$ if $f^{\A}=\oplus$.
\end{proposition}
\begin{proof}
Each $A_i$ derives $a$. For $\land$, a tree of type $1$ from $A_i$ $(i\ge1)$
cannot be $a$, so it is $f(t_1,t_2)$ with both $t_j$ of type $1$ from
$A_{i-1}$; by induction the only one is the complete binary tree of height
$i$ with leaves $b$, of size $2^{i+1}-1$. For $\oplus$, a type-$1$ tree
$f(t_1,t_2)$ needs exactly one child of type $1$; the other can be $a$, so the
least sizes satisfy $s_0=1$, $s_i=s_{i-1}+2$. Type $0$ is always realized by
$a$. Take the maximum over realized pairs.
\end{proof}

The languages $L(G_n)$, $n\ge1$, are not $h$-substitutable for either
observer: $a$ and $f(a,a)$ both have value $0$ and share the context $\hole$,
but the context $c_n=f(\cdots f(f(\hole,b),a)\cdots,a)$ with $n$ nested
$f$'s lies in $\D_{L(G_n)}(a)$ and not in $\D_{L(G_n)}(f(a,a))$, since its
leaf $b$ forces the hole to the level of $A_0$. The lower bound of
Section~\ref{sec:lower} therefore uses a different family.

\subsection{Linear group observers}

\begin{definition}\label{def:linear}
Let $\mathbb G$ be a finite group with identity $1$. A map $f:\mathbb G^k\to \mathbb G$ is a
\emph{linear word operation} if
\[
f(p_1,\dots,p_k)=a_0\,\psi_1(p_{\pi(1)})\,a_1\,\psi_2(p_{\pi(2)})\cdots
\psi_k(p_{\pi(k)})\,a_k
\]
for a permutation $\pi$ of $\{1,\dots,k\}$, elements $a_0,\dots,a_k\in \mathbb G$,
and maps $\psi_j$ each of which is an endomorphism or an anti-endomorphism
($\psi(xy)=\psi(y)\psi(x)$) of $\mathbb G$. A finite $\Sigma$-algebra on $\mathbb G$ whose
operations are all linear word operations is a \emph{linear group observer}.
Set $\kappa=\mathsf D(\mathbb G)$, the Davenport constant
\cite{GeroldingerHalterKoch2006}, if $\mathbb G$ is abelian, and $\kappa=\size{\mathbb G}$
otherwise.
\end{definition}

Over an abelian group (written additively) the linear word operations are
exactly the affine maps $b+\sum_j\varphi_j(p_j)$ with
$\varphi_j\in\mathrm{End}(\mathbb G)$, including constant and projection maps.
Always $\kappa\le q$.

\begin{lemma}\label{lem:word}
For every $s$-context $C$ over a linear group observer there exist a
permutation $\sigma$ of $\{1,\dots,s\}$, elements $g_0,\dots,g_s$, and
maps $\Psi_1,\dots,\Psi_s$, each of them an endomorphism or an
anti-endomorphism, such that
\[
h(C[t_1,\dots,t_s])=g_0\,\Psi_1(h(t_{\sigma(1)}))\,g_1\cdots
\Psi_s(h(t_{\sigma(s)}))\,g_s\quad\text{for all } t_1,\dots,t_s\in\T .
\]
\end{lemma}
\begin{proof}
Induction on $C$. For $C=\hole_1$ take $g_0=g_1=1$ and $\Psi_1=\mathrm{id}$.
Let $C=f(C_1,\dots,C_k)$; a $C_j$ without holes is a ground tree, whose value
is a constant. Substitute the expressions for the $C_j$ into the expression
for $f^{\A}$. An endomorphism maps an expression of the displayed form to
one of the same form with the same order of holes; an anti-endomorphism to
one with the reversed order. Compositions of endomorphisms and
anti-endomorphisms are again of one of the two kinds. Every hole occurs in
exactly one $C_j$ and every argument of $f^{\A}$ occurs once, so each hole
occurs exactly once in the result.
\end{proof}

\begin{lemma}\label{lem:conj}
Let $F(x_1,\dots,x_s)=g_0\Psi_1(x_{\sigma(1)})g_1\cdots\Psi_s(x_{\sigma(s)})g_s$
as in Lemma~\ref{lem:word}, and fix $v_i,v'_i\in \mathbb G$. For
$U\subseteq\{1,\dots,s\}$ let $F_U$ be the value with $x_i=v'_i$ for
$i\in U$ and $x_i=v_i$ otherwise. Put
$P_j=g_0\Psi_1(v_{\sigma(1)})g_1\cdots\Psi_j(v_{\sigma(j)})$,
$\delta_j=\Psi_j(v_{\sigma(j)})^{-1}\Psi_j(v'_{\sigma(j)})$ and
$\varepsilon_j=P_j\delta_jP_j^{-1}$. Then
\[
F_U=\Bigl(\prod_{1\le j\le s,\ \sigma(j)\in U}\varepsilon_j\Bigr)\,F_\emptyset,
\]
the product taken in increasing order of $j$.
\end{lemma}
\begin{proof}
Let $y_j=\Psi_j(v_{\sigma(j)})\delta_j$ if $\sigma(j)\in U$ and
$y_j=\Psi_j(v_{\sigma(j)})$ otherwise, so $F_U=g_0y_1g_1\cdots y_sg_s$. We
show by induction on $j$ that
$g_0y_1g_1\cdots y_j=E_jP_j$ with
$E_j=\prod_{i\le j,\ \sigma(i)\in U}\varepsilon_i$ (with $P_0=g_0$). The case
$j=0$ is trivial. For the step, multiply on the right by
$g_jy_{j+1}$. If $\sigma(j+1)\notin U$ this gives $E_jP_{j+1}$. Otherwise it
gives $E_jP_{j+1}\delta_{j+1}=E_j(P_{j+1}\delta_{j+1}P_{j+1}^{-1})P_{j+1}=
E_{j+1}P_{j+1}$. Finally multiply by $g_s$; with $U=\emptyset$ this gives
$F_\emptyset=P_sg_s$.
\end{proof}

\begin{lemma}\label{lem:zero}
Every sequence $\varepsilon_1,\dots,\varepsilon_\ell$ in a finite group $\mathbb G$
with $\ell\ge\size{\mathbb G}$ has a block with $\varepsilon_a\cdots\varepsilon_b=1$
for some $1\le a\le b\le\ell$. If $\mathbb G$ is abelian and $\ell\ge\mathsf D(\mathbb G)$,
it has a nonempty subsequence with sum $0$.
\end{lemma}
\begin{proof}
The $\ell+1>\size{\mathbb G}$ prefix products $\varepsilon_1\cdots\varepsilon_i$
$(0\le i\le\ell)$ contain two equal ones, $i<i'$; then
$\varepsilon_{i+1}\cdots\varepsilon_{i'}=1$. The abelian statement is the
definition of $\mathsf D(\mathbb G)$.
\end{proof}

\begin{theorem}\label{thm:A}
Let $h$ be a linear group observer and $G$ an RTG whose nonterminals are all
productive, with $\theta=\theta(G)$, $\mu=\mu(G,h)$ and maximal arity $r$.
Then
\[
\tau(G,h)\le\theta+(\kappa-1)\,\mu\,\bigl(1+(r-1)\theta\bigr)
\le\theta+(q-1)\,mq\,(1+r\theta).
\]
\end{theorem}
\begin{proof}
Fix a realized pair $(A,p)$, a tree $t\in L_G(A)$ with $h(t)=p$ of minimum
size, and one derivation of $t$ from $A$. For a node $v$ let $t_v$ be its
subtree and $N(v)$ its nonterminal; $(N(v),h(t_v))$ is realized.

\emph{Paths.} Let $u$ be a proper ancestor of $v$ with
$(N(u),h(t_u))=(N(v),h(t_v))$. Replacing $t_u$ by $t_v$ (and the derivation
below $u$ by that of $t_v$) yields a tree of $L_G(A)$ whose value is
$h_c(h(t_v))=h_c(h(t_u))=p$ for the context $c$ of $u$, and which is
strictly smaller. Hence every root-to-leaf path has at most $\mu$ nodes.

\emph{Big nodes.} Call $v$ big if $\size{t_v}>\theta$, and let $B$ be the set
of big nodes. Ancestors of big nodes are big.

\emph{Antichains.} Let $U$ be a set of pairwise incomparable big nodes and
suppose $\size U\ge\kappa$. For $v\in U$ choose $w_v\in L_G(N(v))$ with
$\size{w_v}\le\theta<\size{t_v}$. Let $C$ be the $\size U$-context obtained
by cutting out the subtrees at $U$. By Lemma~\ref{lem:word}, $h$ of
$C[\dots]$ has the form of Lemma~\ref{lem:conj} with base values $h(t_v)$
and new values $h(w_v)$. By Lemma~\ref{lem:zero} there is a nonempty
$U'\subseteq U$ — a block of consecutive positions of the expression in
general, an arbitrary zero-sum subsequence in the abelian case — whose
product of the $\varepsilon_j$ is $1$; by Lemma~\ref{lem:conj} replacing
$t_v$ by $w_v$ for exactly the $v\in U'$ keeps the value $p$. The result
lies in $L_G(A)$, because each replaced subtree is derived from $N(v)$,
and it is strictly smaller than $t$, a contradiction. Thus every antichain of
big nodes has fewer than $\kappa$ elements.

\emph{Counting.} If $B=\emptyset$ then $\size t\le\theta$. Otherwise $B$ is a
rooted subtree containing the root; its leaves form an antichain, so there
are at most $\kappa-1$ of them, and every node of $B$ lies on a path from the
root to a leaf of $B$, which has at most $\mu$ nodes. Hence
$\size B\le(\kappa-1)\mu$. The children of nodes of $B$ that are not in $B$
number $\sum_{v\in B}\mathrm{arity}(v)-(\size B-1)\le(r-1)\size B+1$, and
each roots a subtree of size at most $\theta$. Therefore
$\size t\le\size B+((r-1)\size B+1)\theta=\theta+\size B(1+(r-1)\theta)$.
\end{proof}

\begin{remark}\label{rem:A}
The draft version of this bound for $f^{\A}(p_1,\dots,p_k)=b_f+\sum_jp_j$
used canonical derivations with a lexicographic tie-break. That argument is
correct, but the tie-break is unnecessary: the threshold $\size{t_v}>\theta$
makes every replacement strictly decreasing. The coefficients $\psi_j$ may
be non-injective, and the operations need not preserve the order of
arguments. Without any assumption on $\A$, the path bound alone gives
$\tau\le\sum_{i<\mu}r^i$; this is a standard pumping estimate.
\end{remark}

The linear dependence on $\mu$ cannot be removed, even for a cyclic group
and unary operations.

\begin{proposition}\label{prop:tight}
Let $q\ge2$ and $m\ge1$ with $\gcd(m,q)=1$, $\Sigma=\{a,g\}$ with $a$
nullary and $g$ unary, and let $h$ map into $\mathbb Z_q$ with $a\mapsto0$
and $g^{\A}(p)=p+1$. Let $G$ have nonterminals $A_0,\dots,A_{m-1}$ and rules
$A_0\to a$ and $A_i\to g(A_{(i+1)\bmod m})$ $(0\le i<m)$. Then
$\theta(G)=m$ and $\mu(G,h)=\tau(G,h)=mq$.
\end{proposition}
\begin{proof}
$L_G(A_i)=\{g^k(a):k\ge0,\ k\equiv-i\pmod m\}$ and $h(g^k(a))=k\bmod q$.
The least such $k$ is largest for $i=1$, where it is $m-1$, so $\theta=m$.
By the Chinese remainder theorem, for every $(i,p)$ the conditions
$k\equiv-i\pmod m$ and $k\equiv p\pmod q$ define one residue class modulo
$mq$; hence all $mq$ pairs are realized, the least tree of type $p$ from
$A_i$ has size $k_0+1$ for the least representative $k_0\in[0,mq-1]$, and
$k_0=mq-1$ occurs (for $i=1$ and $p=q-1$).
\end{proof}

Here Theorem~\ref{thm:A} gives $\tau\le m+(q-1)mq$, since $r=1$ and
$\mathsf D(\mathbb Z_q)=q$; the true value $mq$ shows that the bound is
off by at most a factor $q-1$ for this family.

\subsection{A dichotomy for two-element observers}

We say that $\A$ has property $\mathrm P$ if there is a polynomial $p_{\A}$
with $\tau(G,h)\le p_{\A}(\nrm G,\theta(G))$ for every RTG $G$ with all
nonterminals productive, and property $\mathrm E$ if there are RTGs $G_n$
with $\nrm{G_n}$ and $\theta(G_n)$ polynomial in $n$ and
$\tau(G_n,h)\ge2^{n}$. They are mutually exclusive.

\begin{theorem}\label{thm:D}
Let $\A$ be a two-element $\Sigma$-algebra with $h(\T)=A$. Identify $A$
with $\mathbb Z_2$.
\begin{enumerate}
\item If every operation of $\A$ is affine over $\mathbb Z_2$, then
$\tau(G,h)\le\theta+\mu(1+(r-1)\theta)$; in particular $\A$ has $\mathrm P$.
\item Otherwise there are RTGs $G_n$ with $O(n)$ nonterminals and
rules, with $\theta(G_n)=O(1)$ and $\tau(G_n,h)\ge2^n$, where the
constants depend only on $\A$; in particular $\A$ has $\mathrm E$.
\end{enumerate}
\end{theorem}
\begin{proof}
(1) is Theorem~\ref{thm:A} with $\mathsf D(\mathbb Z_2)=2$. (The notion of
affine map does not depend on which element is called $0$.)

(2) Since $h$ is onto, there are ground terms $\gamma_0,\gamma_1$ with
$h(\gamma_c)=c$. A Boolean function is affine iff all its second
differences $\Delta_i\Delta_jf$ vanish; if $f^{\A}$ is not affine, choose a
point and indices $i\ne j$ where $\Delta_i\Delta_jf^{\A}\ne0$ and fix the
other arguments to that point using the $\gamma_c$. The resulting binary
function is not affine. The eight non-affine binary Boolean functions are
exactly $f(x,y)=((x\oplus\alpha)\land(y\oplus\beta))\oplus\gamma$; it takes
the value $\lnot\gamma$ iff $x=\lnot\alpha$ and $y=\lnot\beta$.

If $\alpha=\beta=\gamma$, put $A_0\to\gamma_0\mid\gamma_1$ and
$A_i\to\gamma_\gamma\mid f(A_{i-1},A_{i-1})$ (realizing the fixed arguments and
the ground terms by auxiliary nonterminals). A tree of value $\lnot\gamma$
from $A_i$ must use the second alternative with both children of value
$\lnot\gamma$, so its least size $s_i$ satisfies $s_i\ge2s_{i-1}$.

Otherwise, if $\alpha\ne\gamma$ then $x\mapsto f(x,\gamma_{\lnot\beta})$ is
$x\mapsto x\oplus1$, and if $\alpha=\gamma\ne\beta$ then
$x\mapsto f(\gamma_{\lnot\alpha},x)$ is. Composing this negation gadget
with $f$ at the inputs and the output as needed gives a constant-size
2-context $\Gamma$ whose value is $1$ iff both arguments have value $1$. Put
$A_0\to\gamma_0\mid\gamma_1$ and $A_i\to\gamma_0\mid\Gamma(A_{i-1},A_{i-1})$
with auxiliary nonterminals for the inner nodes of $\Gamma$. Again the least
size of a value-$1$ tree from $A_i$ at least doubles with $i$.

In both cases each level adds a constant number of nonterminals and rules,
and every nonterminal derives a tree of constant size (via $\gamma_0$ or
$\gamma_\gamma$ at the level below). There are no unit rules: an alternative
$A_i\to\gamma_c$ is written as a copy of the top rule of $\gamma_c$.
\end{proof}

Theorem~\ref{thm:D} concerns representatives only. Section~\ref{sec:lower}
lifts it to characteristic data for the signature $\{a,b,f\}$
(Theorem~\ref{thm:dichotomy}); for general signatures this is open
(Problem~\ref{prob:data}).

\section{Distributional reconstruction and characteristic data}
\label{sec:learn}

\begin{definition}[The operator $\B_h$]\label{def:learner}
For finite $S\subseteq\T$ let $\Sub(S)$ be the set of subtrees of members
of $S$. For $t,u\in\Sub(S)$ let $t\sim u$ if $h(t)=h(u)$ and $c[t],c[u]\in S$
for some context $c$, and let $\equiv$ be the reflexive--transitive closure
of $\sim$ on $\Sub(S)$. $\B_h(S)$ has the $\equiv$-classes as nonterminals,
a rule $[t]\to f([t_1],\dots,[t_k])$ for each $t=f(t_1,\dots,t_k)\in\Sub(S)$,
and start symbols $\{[t]:t\in S\}$. ($\B_h(\emptyset)$ generates
$\emptyset$.)
\end{definition}

$\B_h$ depends only on $S$ and on the fixed observer.

\begin{theorem}[Soundness and monotonicity]\label{thm:sound}
Let $L\in\C_h$.
(1) If $S\subseteq L$ is finite then $L(\B_h(S))\subseteq L$.
(2) If $S\subseteq S'$ then $L(\B_h(S))\subseteq L(\B_h(S'))$.
\end{theorem}
\begin{proof}
(1) If $t\sim u$ then $c\in\D_L(t)\cap\D_L(u)$ and $h(t)=h(u)$, so
$\D_L(t)=\D_L(u)$; hence all members of one $\equiv$-class have the same
distribution. We show by induction on derivations that every tree $s$
derived from a class $X$ satisfies $\D_L(s)=\D_L(t)$ for the members $t$ of
$X$. If the last rule is $X\to f(X_1,\dots,X_k)$, it comes from some
$t=f(t_1,\dots,t_k)\in X$ with $t_j\in X_j$; the subtrees $s_j$ derived from
the $X_j$ satisfy $\D_L(s_j)=\D_L(t_j)$ by induction, and
Lemma~\ref{lem:congruence} gives $\D_L(s)=\D_L(t)$. A start class contains
some $t_0\in S\subseteq L$, so $\hole\in\D_L(t_0)=\D_L(s)$, i.e.\ $s\in L$.

(2) $\Sub(S)\subseteq\Sub(S')$ and $\sim_S\subseteq\sim_{S'}$, so
$[t]_S\mapsto[t]_{S'}$ is well defined and maps rules to rules and start
symbols to start symbols; derivations are mapped to derivations.
\end{proof}

\begin{proposition}[Update time]\label{prop:time}
$\B_h(S)$ can be computed in time $O(r\,n_S\log n_S)$, where
$n_S=\sum_{t\in S}\size t$, for a fixed observer given by tables. It has at
most $n_S$ rules.
\end{proposition}
\begin{proof}
Assign identifiers to distinct subtrees bottom-up, using as key the label and
the identifiers of the children (exact comparison in a balanced search
tree). Assign identifiers to the context of every node occurrence top-down:
the root gets $\hole$, and the $j$-th child of a node labelled $f$ gets the
key consisting of the identifier of the parent's context, $f$, $j$, and the
identifiers of the other children. Two occurrences have equal contexts iff
their identifiers are equal, by induction on the depth of the hole, because
a context with a hole of positive depth decomposes uniquely as its parent
context and one layer. Compute $h$ bottom-up by table lookup. For each pair
(context identifier, value) merge the subtree identifiers occurring there
with union--find. There are $n_S$ occurrences and keys of length $O(r)$.
\end{proof}

Let $G$ be an RTG for $L$ with all nonterminals productive. Its \emph{typed
refinement} $G\times h$ has nonterminals $(A,p)$, rules
$(A,p)\to f((A_1,p_1),\dots,(A_k,p_k))$ for $A\to f(A_1,\dots,A_k)$ in $G$
with $f^{\A}(p_1,\dots,p_k)=p$, and start symbols $(S_0,p)$. By induction
$L_{G\times h}((A,p))=L_G(A)\cap h^{-1}(p)$. Let $G^h$ be its trim: the
realized pairs reachable from a start symbol, with $N$ states and $P'$ rules.
Then $N\le\mu\le mq$, $P'\le\sum_{\rho}q^{\mathrm{arity}(\rho)}\le Pq^r$,
and $L(G^h)=L$, since annotating a derivation of $t\in L$ with the values of
its subtrees yields a derivation of $G\times h$ all of whose states are
realized and reachable.

For each state $x$ fix a least tree $\rho_x\in L_{G^h}(x)$, so
$\size{\rho_x}\le\tau(G,h)$. Fix a shortest sequence of states
$z=x_0,x_1,\dots,x_\ell=x$ from a start state $z$, where each $x_{i+1}$ is a
child in a rule with left-hand side $x_i$; then $\ell\le N-1$. Filling the
siblings along this sequence with their representatives gives a context
$c_x$ with $\size{c_x}\le\ell(1+(r-1)\tau)$ and $c_x[s]\in L$ for all
$s\in L_{G^h}(x)$; for start states $c_x=\hole$. Define
\[
K(G,h)=\{c_x[\rho_x]:x\}\cup
\{c_x[f(\rho_{x_1},\dots,\rho_{x_k})]: x\to f(x_1,\dots,x_k)\text{ a rule of }G^h\}.
\]

\begin{theorem}[Characteristic samples]\label{thm:charsample}
Let $L\in\C_h^{\mathrm{reg}}$ and let $G$ be any RTG for $L$ with all
nonterminals productive. Then $K=K(G,h)$ is a characteristic sample for
$\B_h$ and $L$, with $\#K\le N+P'$ and
\[
\nrm K\le(N+P')\,N\,(1+r\tau)\le(mq+Pq^r)\,mq\,(1+r\tau),
\qquad \tau=\tau(G,h).
\]
\end{theorem}
\begin{proof}
$K\subseteq L$ by construction. Let $K\subseteq S\subseteq L$. By
Theorem~\ref{thm:sound}, $L(\B_h(S))\subseteq L$ and
$L(\B_h(K))\subseteq L(\B_h(S))$, so it suffices to show
$L\subseteq L(\B_h(K))$. Let $\phi(x)=[\rho_x]$, a class of $\B_h(K)$
because $\rho_x$ is a subtree of $c_x[\rho_x]\in K$. For a rule
$x\to f(x_1,\dots,x_k)$ of $G^h$, where $x=(A,p)$ and $x_j=(A_j,p_j)$, the
tree $s=f(\rho_{x_1},\dots,\rho_{x_k})$ belongs to $\Sub(K)$, both $c_x[s]$
and $c_x[\rho_x]$ belong to $K$, and $h(s)=f^{\A}(p_1,\dots,p_k)=p=h(\rho_x)$.
Hence $s\sim\rho_x$, and $\B_h(K)$ contains the rule
$[s]=\phi(x)\to f(\phi(x_1),\dots,\phi(x_k))$. For a start state $x$,
$\rho_x=c_x[\rho_x]\in K$, so $\phi(x)$ is a start symbol. Thus $\phi$ maps
derivations of $G^h$ to derivations of $\B_h(K)$, and $L=L(G^h)\subseteq
L(\B_h(K))$. Each element of $K$ has size at most
$(N-1)(1+(r-1)\tau)+1+r\tau\le N(1+r\tau)$.
\end{proof}

\begin{corollary}\label{cor:linear}
If $h$ is a linear group observer, then every $L\in\C_h^{\mathrm{reg}}$ and
every RTG $G$ for $L$ with all nonterminals productive admit a
characteristic sample for $\B_h$ with
$\nrm K\le(\mu+Pq^r)\,\mu\,\bigl(1+r\theta+r(\kappa-1)\mu(1+(r-1)\theta)\bigr)$.
For fixed $\Sigma$ and $h$ this is $O(\nrm G^3(\theta(G)+1))$.
\end{corollary}
\begin{proof}
Combine Theorems~\ref{thm:A} and~\ref{thm:charsample}, using $N\le\mu\le mq$
and $m,P\le\nrm G$.
\end{proof}

\begin{remark}\label{rem:limit}
Applying $\B_h$ to the content of a text yields, from some point on, only
grammars for $L$ (behaviourally correct identification). The conservative
variant, which keeps its hypothesis while every new datum is generated by it,
TxtEx-identifies $\C_h^{\mathrm{reg}}$: its hypotheses are always sound; if
it changes infinitely often it eventually changes on a content containing
$K$, after which the hypothesis is $L$ and never changes again; if it stops
changing at $H$ then $L(H)\subseteq L$ and no element of $L\setminus L(H)$
ever appears, so $L(H)=L$. The size of $K$ is a property of the target
presentation; the operator never sees $G$.
\end{remark}

\begin{example}\label{ex:L1}
Let $\Sigma=\{a,b,g,f\}$ and $h_\land$ be as in Section~\ref{sec:lower},
and let $L_1$ be the set of trees with all leaves at depth $1$:
\[
L_1=\{g(a),\,g(b),\,f(a,a),\,f(a,b),\,f(b,a),\,f(b,b)\}.
\] For the grammar $A_0\to a\mid b$,
$A_1\to g(A_0)\mid f(A_0,A_0)$ the sample $K(G,h_\land)$ is all of $L_1$.
In $\B_{h_\land}(L_1)$ the five trees of value $0$ share the context
$\hole$ and form one class $Z$; $f(b,b)$, $a$ and $b$ form singleton
classes. The rules are
\begin{gather*}
Z\to g([a])\mid g([b])\mid f([a],[a])\mid f([a],[b])\mid f([b],[a]),\\
[f(b,b)]\to f([b],[b]),
\end{gather*}
together with $[a]\to a$ and $[b]\to b$, and the start classes are $Z$ and
$[f(b,b)]$; the hypothesis generates $L_1$. Without $f(b,b)$ in the
sample the class $[f(b,b)]$ disappears and the hypothesis is
$L_1\setminus\{f(b,b)\}$. Section~\ref{sec:lower} shows that no learner
can avoid seeing the corresponding tree $b_n$, whose size grows
exponentially with $n$.
\end{example}

\section{An exponential lower bound for every learner}\label{sec:lower}

\subsection{A family with a unary symbol}\label{subsec:unary}

Let $\Sigma=\{a,b,g,f\}$ with $a,b$ nullary, $g$ unary and $f$ binary. Let
$h_\land$ and $h_\oplus$ be the observers on $\{0,1\}$ with $a\mapsto0$,
$b\mapsto1$, $g^{\A}\equiv0$, and $f^{\A}=\land$, respectively
$f^{\A}=\oplus$. The observer $h_\oplus$ is affine, hence a linear group
observer.

For $n\ge0$ let $L_n$ be the set of trees all of whose leaves have depth
exactly $n$, let $b_0=b$ and $b_i=f(b_{i-1},b_{i-1})$, so that
$\size{b_n}=2^{n+1}-1$, and let $L_n^-=L_n\setminus\{b_n\}$.

\begin{lemma}\label{lem:family}
(1) $L_0=\{a,b\}$ and $L_i=\{g(u):u\in L_{i-1}\}\cup\{f(u,v):u,v\in
L_{i-1}\}$. (2) The RTG $G_n$: $A_0\to a\mid b$,
$A_i\to g(A_{i-1})\mid f(A_{i-1},A_{i-1})$, start $A_n$, generates $L_n$; the
RTG $G_n^-$ with the rules of $A_0,\dots,A_{n-1}$ together with $B_0\to a$
and $B_i\to g(A_{i-1})\mid f(B_{i-1},A_{i-1})\mid f(A_{i-1},B_{i-1})$
$(1\le i\le n)$, start $B_n$, generates $L_n^-$. Both are reduced, have at
most $2n+1$ nonterminals and $5n+1$ rules ($n+1$ and $2n+2$ for $G_n$), and
$\theta(G_n)=\theta(G_n^-)=n+1$.
(3) $b_n$ is the only tree of $L_n$ of $h_\land$-value $1$; hence
$L_n^-=L_n\cap h_\land^{-1}(0)$ and $\tau(G_n,h_\land)=2^{n+1}-1$.
\end{lemma}
\begin{proof}
(1) is immediate from the definition of depth. (2) $L(A_i)=L_i$ by (1). By
induction $L(B_i)=L_i\setminus\{b_i\}$: $g(u)\ne b_i$, and
$f(u,v)\ne b_i$ iff $u\ne b_{i-1}$ or $v\ne b_{i-1}$. Every $A_i$ and $B_i$
derives $g^i(a)$ (size $i+1$), and no tree of $L_i$ is smaller, since it has a
leaf at depth $i$. $A_i$ $(i<n)$ is reachable through $B_{i+1}\to g(A_i)$,
and $B_i$ through $B_{i+1}\to f(B_i,A_i)$. (3) A tree with a $g$ has value
$0$ at that node and hence at every ancestor, since $0\land x=0$; an
$f$-tree has value $1$ iff all leaves are $b$.
\end{proof}

\begin{lemma}\label{lem:subst}
(1) $L_n$ is $h$-substitutable for every observer $h$ (in particular for the
one-element observer). (2) If $L\in\C_h$ and $F$ is a set of values then
$L\cap h^{-1}(F)\in\C_h$. Hence $L_n,L_n^-\in\C_{h_\land}^{\mathrm{reg}}$.
(3) For $n\ge2$, $L_n^-\notin\C_{h_\oplus}$.
\end{lemma}
\begin{proof}
(1) Call $t$ $k$-balanced if all its leaves have depth $k$ in $t$. If
$c[t]\in L_n$ and the hole of $c$ has depth $d$, then $t$ is
$(n-d)$-balanced and all other leaves of $c$ have depth $n$. Conversely, if
$t$ is $k$-balanced and $c$ has its hole at depth $n-k$ and all other leaves
at depth $n$, then $c[t]\in L_n$. Hence $\D_{L_n}(t)$ is empty or equals a set
depending only on $k$, and two trees sharing a context have the same $k$.

(2) $\D_{L\cap h^{-1}(F)}(t)=\{c\in\D_L(t):h_c(h(t))\in F\}$. If
$h(t)=h(u)$ and $t,u$ share a context in $L\cap h^{-1}(F)$, they share it in
$L$, so $\D_L(t)=\D_L(u)$, and the filters coincide because they depend on
$t$ only through $h(t)$. Regularity of $L_n^-$ is
Lemma~\ref{lem:family}(2).

(3) Let $t=b_{n-1}$ and $u=g^{n-1}(a)$. Both have $h_\oplus$-value $0$
($b_{n-1}$ has $2^{n-1}$ leaves $b$, an even number since $n\ge2$). The
context $f(\hole,g^{n-1}(a))$ lies in $\D_{L_n^-}(t)\cap\D_{L_n^-}(u)$, while
$f(\hole,b_{n-1})$ lies in $\D_{L_n^-}(u)$ but not in $\D_{L_n^-}(t)$.
\end{proof}

\begin{theorem}\label{thm:C}
Let $n\ge0$.
\begin{enumerate}
\item Let $\B$ be any set-driven operator with characteristic samples for
both $L_n$ and $L_n^-$ (for instance, any set-driven operator with
characteristic samples for every member of $\C_{h_\land}^{\mathrm{reg}}$,
such as $\B_{h_\land}$). Every characteristic sample $K$ of $L_n$ for $\B$
contains $b_n$, so $\nrm K\ge2^{n+1}-1$.
\item Let $M$ be any learner that TxtEx-identifies $L_n$ and $L_n^-$. Every
locking sequence of $M$ for $L_n$ contains $b_n$.
\end{enumerate}
The grammars $G_n,G_n^-$ have size $O(n)$ and thickness $n+1$; $\Sigma$
and $h_\land$ do not depend on $n$.
\end{theorem}
\begin{proof}
(1) Suppose $K\subseteq L_n^-$ and let $K^-$ be a characteristic sample of
$L_n^-$. The set $S=K\cup K^-$ satisfies $K\subseteq S\subseteq L_n$ and
$K^-\subseteq S\subseteq L_n^-$, so $L(\B(S))=L_n$ and $L(\B(S))=L_n^-$, a
contradiction. Neither soundness nor monotonicity of $\B$ is used.

(2) Let $\sigma$ be a locking sequence for $L_n$ with all its elements in
$L_n^-$, and let $T$ be a text for $L_n^-$. Then $\sigma T$ is a text for
$L_n^-$, so $M(\sigma T[k])$ is eventually a grammar for $L_n^-$. But
$T[k]$ consists of elements of $L_n$, so $M(\sigma T[k])=M(\sigma)$ is a
grammar for $L_n\ne L_n^-$.
\end{proof}

The bound concerns the total number of expanded nodes. It is not a lower
bound on the number of examples, on running time, or on DAG-compressed
input: $b_n$ has a DAG with $n+1$ nodes.

\begin{corollary}[Same carrier, same signature]\label{cor:sep}
For $\Sigma=\{a,b,g,f\}$ and the carrier $\{0,1\}$ with the same values of
$a,b,g$, the observer with $f^{\A}=\oplus$ admits characteristic samples of
total size $O(\nrm G^3(\theta+1))$ for every member of its class and every
presentation (Corollary~\ref{cor:linear}), whereas for $f^{\A}=\land$ there
are presentations of size $O(n)$ and thickness $n+1$ for which every
learner needs a datum of size $2^{n+1}-1$ (Theorem~\ref{thm:C}). The
targets $L_n$ belong to both classes; $L_n^-$ belongs only to the second
(Lemma~\ref{lem:subst}).
\end{corollary}

\begin{remark}
The argument is the tree analogue of the rare-type argument of
\cite[Proposition rare-type]{KuriyamaClass}, with $L^{\setminus m}$
replaced by $L\cap h^{-1}(F)$. For strings typed onto the two-element
semilattice, data are polynomial when exactly one letter has the identity
type \cite[Theorem~B]{KuriyamaClass}. Here only the leaf $b$ has the
identity value $1$, and the data are exponential, because the branching
symbol requires all leaves to agree. The two settings differ (concatenation
is associative, $f$ is a free symbol), so this shows that the string
boundary does not transfer, not that it is wrong. A three-element observer
with $f(1,1)=1$ and value $2$ otherwise, and the family where each level
contains $g^i(a)$ and $f$-trees over the level below, gives the same bound;
that family is $h$-substitutable (by the argument of
Lemma~\ref{lem:subst}, since a $g$-node lies only above a pure $g$-chain)
but, for $n\ge1$, not substitutable outright: $a$ and $b$ share an
$f$-context with all other leaves $a$, whereas only $a$ occurs in the context
$g^n(\hole)$.
\end{remark}

\subsection{Without a unary symbol}\label{subsec:marker}

In $L_n$ the symbol $g$ supplies, at every level, a short tree of value $0$
that fills a level position. We now show that it is not needed: the bound
holds over $\Sigma'=\{a,b,f\}$, the signature of
Proposition~\ref{prop:andxor}.

\begin{remark}[Direct substitutes fail]\label{rem:g}
Over $\Sigma'$ the two most direct substitutes for $g$ fail
$h_\land$-substitutability. (i) Padding by $f(x,a)$, i.e.\
$A_0\to a\mid b$, $A_i\to f(A_{i-1},P)\mid f(A_{i-1},A_{i-1})$, $P\to a$:
for $n=2$, the trees $a$ and $f(a,a)$ have value $0$ and share the context
$f(f(a,a),\hole)$, whereas $f(f(\hole,b),a)$ accepts $a$ but not $f(a,a)$.
(ii) The language of trees all of whose $b$-leaves have depth $n$: for
$n=2$, $f(a,a)$ and $f(f(a,a),f(b,b))$ have value $0$ and share $\hole$,
whereas $f(\hole,a)$ accepts only the first. In both cases a padding tree
and a level tree occupy the same position. The family below separates the
two kinds of positions by a marker leaf.
\end{remark}

Let $h_\land$ and $h_\oplus$ now denote the observers of
Proposition~\ref{prop:andxor} on $\Sigma'$ ($a\mapsto0$, $b\mapsto1$,
$f^{\A}=\land$, respectively $\oplus$). Put $M_0=\{b\}$ and, for $k\ge1$,
\[
I_k=\{f(u,v):u,v\in M_{k-1}\},\qquad
M_k=\{f(x,b):x\in I_k\}\cup\{f(u,a):u\in M_{k-1}\}.
\]
Let $\beta_0=b$, $\beta_k=f(f(\beta_{k-1},\beta_{k-1}),b)$, so
$\size{\beta_k}=2^{k+2}-3$, and $M_n^-=M_n\setminus\{\beta_n\}$.

\begin{lemma}\label{lem:marker-grammar}
Let $n\ge2$. (1) The RTG $H_n$ with $A_0\to b$, $P_a\to a$, $P_b\to b$ and,
for $1\le k\le n$, $C_k\to f(A_{k-1},A_{k-1})$ and
$A_k\to f(C_k,P_b)\mid f(A_{k-1},P_a)$, start $A_n$, is reduced and
generates $M_n$; it has $2n+3$ nonterminals and $3n+3$ rules.
(2) The RTG $H_n^-$ with the rules of $A_0,\dots,A_{n-1}$,
$C_1,\dots,C_{n-1}$, $P_a$, $P_b$, the rule $B_1\to f(A_0,P_a)$ and, for
$2\le k\le n$, $D_k\to f(B_{k-1},A_{k-1})\mid f(A_{k-1},B_{k-1})$ and
$B_k\to f(D_k,P_b)\mid f(A_{k-1},P_a)$, start $B_n$, is reduced and
generates $M_n^-$; it has $4n$ nonterminals and $7n-3$ rules.
(3) $\theta(H_n)=\theta(H_n^-)=4n-1$.
(4) $\beta_n$ is the only tree of $M_n$ of $h_\land$-value $1$, so
$M_n^-=M_n\cap h_\land^{-1}(0)$ and $\tau(H_n,h_\land)\ge2^{n+2}-3$.
\end{lemma}
\begin{proof}
(1) $L(C_k)=I_k$ and $L(A_k)=M_k$ by induction. (2) By induction
$L(B_k)=M_k\setminus\{\beta_k\}$ and $L(D_k)=I_k\setminus
\{f(\beta_{k-1},\beta_{k-1})\}$: $f(u,a)\ne\beta_k$ always, $f(x,b)=\beta_k$
iff $x=f(\beta_{k-1},\beta_{k-1})$, and $f(u,v)\ne f(\beta_{k-1},\beta_{k-1})$
iff $u\ne\beta_{k-1}$ or $v\ne\beta_{k-1}$; for $k=1$, $M_1=\{f(f(b,b),b),
f(b,a)\}$ and $\beta_1=f(f(b,b),b)$. Reachability is immediate from the
rules. (3) The least tree of $M_k$ is $f(\cdots f(b,a)\cdots,a)$ of size
$2k+1$, since each level adds at least two nodes; the least tree of $I_k$,
and of $L(D_k)$ for $k\ge2$, has size $1+2(2k-1)=4k-1$. The maximum,
$4n-1$, is attained at $C_n$, respectively $D_n$. (4) $h_\land(f(u,a))=0$ and
$h_\land(f(f(u,v),b))=h_\land(u)\land h_\land(v)$.
\end{proof}

\begin{lemma}\label{lem:marker-subst}
(1) For every $n\ge0$, $M_n$ is substitutable outright, hence
$h$-substitutable for every observer $h$, and $M_n^-\in
\C_{h_\land}^{\mathrm{reg}}$. (2) For $n\ge2$, $M_n^-\notin\C_{h_\oplus}$.
\end{lemma}
\begin{proof}
(i) \emph{Disjointness.} The sets $\{a\}$, $M_k$ $(k\ge0)$ and $I_k$
$(k\ge1)$ are pairwise disjoint. Indeed $a$ belongs to none of the others,
$M_0=\{b\}$ contains no $f$-rooted tree, and if $t=f(x,y)\in M_j\cap I_k$
then $y\in\{a,b\}\cap M_{k-1}$, which forces $y=b$, $k=1$ and $t=f(b,b)$;
but $f(b,b)\notin M_j$ because $b\notin I_j$.
Disjointness of $M_j$ and $M_k$, and of $I_j$ and $I_k$, for $j\ne k$
follows by induction on the size of $t$, looking at the second child ($a$ or
$b$) and then at the first.

(ii) \emph{Roles.} Call a context $c$ valid if $c[t_0]\in M_n$ for some
$t_0$. Assign roles to the nodes on the path from the root of $c$ to its hole:
the root has role $\mathrm{lev}_n$. A node of role $\mathrm{lev}_k$
$(k\ge1)$ has the form $f(x,y)$. If the hole lies in $x$, then $x$ has role
$\mathrm{inn}_k$ when $y=b$ and $\mathrm{lev}_{k-1}$ when $y=a$. If the hole
lies in $y$, then $y$ has role $\mathrm{mrk}_b$ when $x\in I_k$ and
$\mathrm{mrk}_a$ when $x\in M_{k-1}$; by (i) exactly one of these holds, and
validity guarantees that the alternatives listed are the only ones. Both
children of a node of role $\mathrm{inn}_k$ have role $\mathrm{lev}_{k-1}$.
Nodes of role $\mathrm{lev}_0$, $\mathrm{mrk}_a$, $\mathrm{mrk}_b$ are leaves.
Let $\rho(c)$ be the role of the hole and set $F(\mathrm{lev}_k)=M_k$,
$F(\mathrm{inn}_k)=I_k$, $F(\mathrm{mrk}_a)=\{a\}$,
$F(\mathrm{mrk}_b)=\{b\}$.

\emph{Claim:} for valid $c$ and every tree $s$, $c[s]\in M_n$ iff
$s\in F(\rho(c))$. Proceed from the hole upwards. The off-path child of each
ancestor is the same as in $c[t_0]$. For an ancestor of role $\mathrm{lev}_k$
the membership in $M_k$ is equivalent, by (i), to the membership of its
on-path child in the set prescribed by that child's role (for instance, if
the hole is in $y$ and $x\in I_k$, then $f(x,y)\in M_k$ iff $y=b$, since
$x\notin M_{k-1}$). For an ancestor of role $\mathrm{inn}_k$ the off-path
child lies in $M_{k-1}$, so the membership in $I_k$ is equivalent to that of
the on-path child in $M_{k-1}$.

Hence $\D_{M_n}(s)=\{c\text{ valid}:s\in F(\rho(c))\}$. By (i), the roles
$\rho$ with $s\in F(\rho)$ are $\{\mathrm{lev}_0,\mathrm{mrk}_b\}$ for
$s=b$, $\{\mathrm{mrk}_a\}$ for $s=a$, $\{\mathrm{lev}_k\}$ for $s\in M_k$
$(k\ge1)$ and $\{\mathrm{inn}_k\}$ for $s\in I_k$. If $s,s'$ share a context
$c$, both lie in $F(\rho(c))$, so they have the same set of roles and
$\D_{M_n}(s)=\D_{M_n}(s')$. The statement on $M_n^-$ follows from
Lemma~\ref{lem:marker-grammar}(4) and Lemma~\ref{lem:subst}(2).

(2) Under $h_\oplus$ we have $h_\oplus(f(u,a))=h_\oplus(u)$ and
$h_\oplus(f(f(u,v),b))=h_\oplus(u)\oplus h_\oplus(v)\oplus1$, so every tree
of every $M_k$ has value $1$. Let $t=\beta_{n-1}$ and
$u=f(\cdots f(b,a)\cdots,a)\in M_{n-1}$, which differ since $n-1\ge1$. The
context $f(\hole,a)$ lies in $\D_{M_n^-}(t)\cap\D_{M_n^-}(u)$, whereas
$f(f(\hole,\beta_{n-1}),b)$ lies in $\D_{M_n^-}(u)$ but not in
$\D_{M_n^-}(t)$.
\end{proof}

\begin{theorem}\label{thm:C2}
Let $n\ge2$. Over $\Sigma'=\{a,b,f\}$ with $h_\land$, the conclusions of
Theorem~\ref{thm:C} hold for the pair $(M_n,M_n^-)$ with $\beta_n$ in place
of $b_n$: every characteristic sample of $M_n$, for every set-driven
operator with characteristic samples for both $M_n$ and $M_n^-$, and every
locking sequence of $M_n$, for every learner that TxtEx-identifies both,
contains $\beta_n$, of size $2^{n+2}-3$. The grammars $H_n,H_n^-$ have
$O(n)$ rules and thickness $4n-1$.
\end{theorem}
\begin{proof}
Lemmas~\ref{lem:marker-grammar} and~\ref{lem:marker-subst} give the
hypotheses used in the proof of Theorem~\ref{thm:C}, which applies
verbatim.
\end{proof}

\begin{corollary}\label{cor:sep2}
On the signature $\{a,b,f\}$ with $a\mapsto0$, $b\mapsto1$, the observer
$f^{\A}=\oplus$ admits characteristic samples of total size
$O(\nrm G^3(\theta+1))$ for every member of its class and every
presentation, whereas for $f^{\A}=\land$ there are presentations of size
$O(n)$ and thickness $4n-1$ for which every learner needs a datum of size
$2^{n+2}-3$. Thus the two observers of Proposition~\ref{prop:andxor},
which separate typed representatives, also separate characteristic data.
\end{corollary}

\subsection{\texorpdfstring{All non-affine two-element observers on $\{a,b,f\}$}{All non-affine two-element observers on {a,b,f}}}
\label{subsec:dichotomy}

The proof of Lemma~\ref{lem:marker-subst} uses only a syntactic property of
the grammar, which we now isolate.

\begin{lemma}[Role lemma]\label{lem:role}
Let $G$ be an RTG with start symbol $S_0$ whose nonterminals are all
productive, such that
\begin{itemize}
\item[(D)] distinct rules have distinct right-hand sides: if
$X\to f(Y_1,\dots,Y_k)$ and $X'\to f(Y_1,\dots,Y_k)$ are rules then $X=X'$;
\item[(R)] if $X\to f(Y_1,\dots,Y_k)$ and $X\to f(Z_1,\dots,Z_k)$ are
distinct rules, then $Y_i\ne Z_i$ for at least two indices $i$.
\end{itemize}
Then $L(G)$ is substitutable, hence $h$-substitutable for every observer
$h$.
\end{lemma}
\begin{proof}
By (D) and induction on $t$, every tree $t$ belongs to $L_G(X)$ for at most
one nonterminal $X$, which we denote $\nu(t)$: if $t=f(t_1,\dots,t_k)$ is
derived by $X\to f(Y_1,\dots,Y_k)$ then $Y_i=\nu(t_i)$, so the right-hand
side, and by (D) the left-hand side, is determined by $t$.

\emph{Claim.} For every nonterminal $Z$ and every context $c$ with
$c[t_0]\in L_G(Z)$ for some $t_0$, there is a nonterminal $X_Z(c)$ such that
$c[s]\in L_G(Z)$ iff $s\in L_G(X_Z(c))$, for all trees $s$. We use induction
on the depth of the hole. For $c=\hole$ take $X_Z(c)=Z$. Otherwise
$c=f(t_1,\dots,t_{j-1},c',t_{j+1},\dots,t_k)$, and $c[s]\in L_G(Z)$ iff some
rule $Z\to f(Y_1,\dots,Y_k)$ satisfies $t_i\in L_G(Y_i)$ for $i\ne j$ and
$c'[s]\in L_G(Y_j)$. The first condition forces $Y_i=\nu(t_i)$ for $i\ne j$;
two distinct rules satisfying it would agree outside position $j$,
contradicting (R). Hence exactly one rule satisfies it (one exists because
of $t_0$), $c'[t_0]\in L_G(Y_j)$, and the claim follows from the induction
hypothesis applied to $Y_j$ and $c'$.

Applying the claim with $Z=S_0$, we get
$\D_{L(G)}(s)=\{c:c\text{ valid},\ \nu(s)=X_{S_0}(c)\}$, where $c$ is valid if
$c[t_0]\in L(G)$ for some $t_0$. If $s$ and $s'$ share a context $c$, then
$\nu(s)=X_{S_0}(c)=\nu(s')$, and therefore $\D_{L(G)}(s)=\D_{L(G)}(s')$.
\end{proof}

Condition (D) is bottom-up determinism; together with (R) it resembles the
reversibility conditions for tree automata of \cite{LopezSempereGarcia2004}
(for strings, the relation between substitutable and reversible languages is
discussed in \cite{ClarkEyraud2007}). We have not checked whether the lemma
appears there. The grammar $G_n$ of Lemma~\ref{lem:family} satisfies (D)
and (R), and so does $H_n$ once $P_b$ is identified with $A_0$; this gives
second proofs of Lemmas~\ref{lem:subst}(1) and~\ref{lem:marker-subst}(1).

\begin{theorem}[Data dichotomy on $\{a,b,f\}$]\label{thm:dichotomy}
Let $\Sigma'=\{a,b,f\}$ and let $h$ be an observer into a two-element
algebra with $h(a)\ne h(b)$; write $h(a)=0$ and $h(b)=1$.
\begin{enumerate}
\item If $f^{\A}$ is affine over $\mathbb Z_2$, every
$L\in\C_h^{\mathrm{reg}}$ and every RTG $G$ for $L$ with all nonterminals
productive admit a characteristic sample for $\B_h$ of total size
$O(\nrm G^3(\theta(G)+1))$.
\item Otherwise, for every $n\ge1$ there is an RTG $G_n$ satisfying (D)
and (R), with at most $4n+2$ rules and $\theta(G_n)\le8n$, such that
$L(G_n)\in\C_h^{\mathrm{reg}}$ and the following hold. Every characteristic
sample of $L(G_n)$, for every set-driven operator with characteristic
samples throughout $\C_h^{\mathrm{reg}}$, contains a tree with $2^{n+2}-3$
nodes. Every locking sequence of $L(G_n)$, for every learner that
TxtEx-identifies $\C_h^{\mathrm{reg}}$, contains such a tree.
\end{enumerate}
\end{theorem}
\begin{proof}
(1) is Corollary~\ref{cor:linear}.

(2) As in the proof of Theorem~\ref{thm:D},
$f^{\A}(x,y)=((x\oplus\alpha)\land(y\oplus\beta))\oplus\gamma$ for some
$\alpha,\beta,\gamma\in\{0,1\}$. It suffices to find $G_n$ satisfying (D)
and (R), with the stated size and thickness, such that some value $r$ is
taken by exactly one tree $\beta_n$ of $L(G_n)$, of size $2^{n+2}-3$.
Indeed, $L=L(G_n)$ is then in $\C_h^{\mathrm{reg}}$ by
Lemma~\ref{lem:role}, $L^-=L\cap h^{-1}(1\oplus r)=L\setminus\{\beta_n\}$ is
in $\C_h^{\mathrm{reg}}$ by Lemma~\ref{lem:subst}(2), and the proof of
Theorem~\ref{thm:C} applies to the pair $(L,L^-)$.

\emph{Symmetries.} Let $\pi$ exchange the letters $a$ and $b$ in every tree
and put $h^\pi(t)=1\oplus h(\pi(t))$; let $\mu$ exchange the two children of
every $f$-node and put $h^\mu(t)=h(\mu(t))$. Both are observers on
$\Sigma'$ with $a\mapsto0$, $b\mapsto1$, and their operations have the
parameters $(1\oplus\alpha,1\oplus\beta,1\oplus\gamma)$ and
$(\beta,\alpha,\gamma)$, respectively. Applying $\pi$ (or $\mu$) to the
rules of a grammar preserves its size, its thickness and conditions (D) and
(R), and maps the unique tree of value $r$ for $h$ to the unique tree of
value $1\oplus r$ (or $r$) for $h^\pi$ (or $h^\mu$). The orbits of
$(\alpha,\beta,\gamma)$ under these two involutions are
$\{000,111\}$, $\{001,110\}$ and $\{010,011,100,101\}$, so it suffices to
treat $(0,0,0)$, $(0,0,1)$ and $(0,1,0)$, i.e.\ $x\land y$,
$\lnot(x\land y)$ and $x\land\lnot y$.

\emph{Base families.} In all three cases $G_n$ has the rules $A_0\to b$ and
$P\to a$, start $A_n$, and for $1\le k\le n$:
\begin{center}
\begin{tabular}{lll}
$x\land y$: & $C_k\to f(A_{k-1},A_{k-1})$, &
$A_k\to f(C_k,A_0)\mid f(A_{k-1},P)$;\\
$\lnot(x\land y)$: & $C_k\to f(A_{k-1},A_{k-1})$,\
$E_k\to f(A_{k-1},P)$, &
$A_k\to f(C_k,A_0)\mid f(A_0,E_k)$;\\
$x\land\lnot y$: & $N_k\to f(A_0,A_{k-1})$, &
$A_k\to f(A_{k-1},N_k)\mid f(P,A_{k-1})$.
\end{tabular}
\end{center}
Thus each $A_k$ derives a \emph{branching gadget} $\Gamma(u,v)$ and a
\emph{padding gadget} $\Pi(u)$ with $u,v\in L(A_{k-1})$, namely
$\Gamma(u,v)=f(f(u,v),b)$, $f(f(u,v),b)$, $f(u,f(b,v))$ and
$\Pi(u)=f(u,a)$, $f(b,f(u,a))$, $f(a,u)$ in the three cases. A direct
computation gives $h(\Gamma(u,v))=h(u)\land h(v)$ and $h(\Pi(u))=0$ in each
case; for instance, for $\lnot(x\land y)$,
$h(f(f(u,v),b))=\lnot(\lnot(h(u)\land h(v))\land1)$ and
$h(f(b,f(u,a)))=\lnot(1\land\lnot(h(u)\land0))=0$. By induction, the only
tree of $L(A_k)$ of value $1$ is $\beta_k=\Gamma(\beta_{k-1},\beta_{k-1})$
with $\beta_0=b$, and $\size{\beta_k}=2\size{\beta_{k-1}}+3=2^{k+2}-3$.

Condition (D) holds by inspection, since the right-hand sides listed are
pairwise distinct. For (R), the only nonterminals with two rules are the
$A_k$, and their two right-hand sides differ in both argument positions
($C_k\ne A_{k-1}$ and $A_0\ne P$; $C_k\ne A_0$ and $A_0\ne E_k$;
$A_{k-1}\ne P$ and $N_k\ne A_{k-1}$). There are at most $4n+2$ rules.
The least tree of $L(A_k)$ is $\Pi^k(b)$, of size $2k+1$, $4k+1$ and $2k+1$
respectively. Hence $\theta(G_n)$ equals $4n-1$ (attained at $C_n$),
$\max(4n+1,8n-5)$ (at $A_n$ or $C_n$) and $2n+1$ (at $A_n$ and $N_n$); in
each case $\theta(G_n)\le8n$.
\end{proof}

\begin{corollary}\label{cor:dichotomy}
For $\Sigma'=\{a,b,f\}$ and an observer $h$ into a two-element algebra with
$h(a)\ne h(b)$, the following are equivalent:
(i) $f^{\A}$ is affine;
(ii) typed representatives are polynomial: $\tau(G,h)\le
p(\nrm G,\theta(G))$ for a polynomial $p$ and all RTGs $G$ with all
nonterminals productive;
(iii) $\B_h$ has characteristic samples for every member of
$\C_h^{\mathrm{reg}}$ whose total size is polynomial in $\nrm G$ and
$\theta(G)$ for every presentation $G$;
(iv) some set-driven operator has such characteristic samples.
\end{corollary}
\begin{proof}
(i)$\Rightarrow$(ii) and (ii)$\Rightarrow$(i) are Theorem~\ref{thm:D};
(i)$\Rightarrow$(iii) is Theorem~\ref{thm:dichotomy}(1);
(iii)$\Rightarrow$(iv) is trivial; (iv)$\Rightarrow$(i) follows from
Theorem~\ref{thm:dichotomy}(2), since $\nrm{G_n}\le3(4n+2)$ and
$\theta(G_n)\le8n$, whereas $2^{n+2}-3$ grows exponentially.
\end{proof}

\section{Related work and limitations}

\paragraph{Known ingredients.}
The operator $\B_h$ is the typed form of the substitutable-language learner
\cite{ClarkEyraud2007}; its soundness and the characteristic set with one example per nonterminal
and per rule are the specializations of
\cite[Theorem~1, Lemma~3]{Yoshinaka2015} to regular tree grammars with a
typing, and tree-substitutable learning appears for simple context-free tree
grammars in \cite{KasprzikYoshinaka2011}. Distributional learning of
nonlinear tree grammars \cite{CKKY2016} is outside our scope. Other
positive-data learners for subclasses of regular tree languages include
reversible tree languages \cite{LopezSempereGarcia2004} and the classes of
\cite{Fernau2007}; with membership queries the whole class is learnable
\cite{BesombesMarion2007}. We have not compared their characteristic data
with ours. The path
bound in Theorem~\ref{thm:A} is the usual pumping argument for products of
tree grammars with finite algebras; the zero-sum step is a standard use of
the Davenport constant. We have not found prior work bounding typed
representatives of regular tree grammars by zero-product arguments, but our
search was limited, and we make no priority claim for
Theorems~\ref{thm:A}, \ref{thm:D}, \ref{thm:C}, \ref{thm:C2}
or~\ref{thm:dichotomy}, or for Lemma~\ref{lem:role}.

\paragraph{What is new here, as far as we can tell.}
(a) The extension of the zero-sum argument to non-abelian groups with linear
word operations through the conjugation formula of Lemma~\ref{lem:conj}.
(b) The dichotomy for two-element observers at the level of
representatives, and on $\{a,b,f\}$ at the level of characteristic data for
every learner (Corollary~\ref{cor:dichotomy}).
(c) Learner-independent exponential lower bounds from compact grammars of
small thickness whose languages are substitutable outright, obtained from
the role lemma; in particular for a two-element semilattice observer with
one identity-valued leaf, contrasted with the affine observer on the same
carrier and signature.

\paragraph{Limitations.}
Only regular tree grammars without unit rules and with one start symbol are
treated. Sizes are expanded node counts. The upper bounds are polynomial for
fixed $\Sigma$ and $h$; uniformly in $r$ and $q$ the factor $q^r$ in $P'$ is
exponential. The lower bound concerns total data size, not sample
cardinality or computation time. The data dichotomy is proved for the
signature $\{a,b,f\}$ only; Theorem~\ref{thm:D} covers representatives for
every signature.

\section{Open problems}

\begin{problem}\label{prob:data}
Extend Theorem~\ref{thm:dichotomy} to two-element observers on arbitrary
signatures. The new difficulties are operations of higher arity whose other
arguments must be fixed by ground terms that are not leaves, and unary
operations: the gadgets must still satisfy (D) and (R) of
Lemma~\ref{lem:role}, which fails, for instance, when the subtrees of a
fixed ground term also occur as level trees. Beyond two elements, is
characteristic data polynomial exactly when typed representatives are?
\end{problem}

\begin{problem}
Classify finite algebras with property $\mathrm P$. For group carriers,
are operations with repeated variables (e.g.\ commutators in
non-nilpotent groups) of type $\mathrm E$? Is $\kappa-1$ the right factor in
Theorem~\ref{thm:A}, and can $\size{\mathbb G}$ be replaced by an ordered Davenport
constant for non-abelian $\mathbb G$?
\end{problem}

\begin{problem}
Transfer the results to Yoshinaka's $\Sigma$-grammars. The proof of
Theorem~\ref{thm:A} uses independent children, additivity of expanded size,
one-hole context transport and the absence of copying; each must be
re-examined for multi-sorted and nonlinear operations.
\end{problem}

\appendix
\section{Computational checks}
The following were checked by exact integer computation (scripts and logs
in \nolinkurl{research/round1/tools} and \nolinkurl{research/round1/results}). They support, but
do not replace, the proofs. (i) The typed least-size solver agrees with
brute-force enumeration on 756 typed pairs of random grammars. (ii)
Proposition~\ref{prop:andxor} for $0\le n\le12$. (iii) Theorem~\ref{thm:A}
on about 1500 random grammars over $\mathbb Z_2$, $\mathbb Z_3$,
$\mathbb Z_4$, $\mathbb Z_2^2$, $\mathbb Z_5$, $\mathbb Z_6$ and $S_3$ (with
all endomorphisms and anti-endomorphisms), with no violation. (iv) The
families of Theorem~\ref{thm:D}(2) for all eight non-affine binary
operations, $1\le n\le10$. (v) Lemmas~\ref{lem:family}
and~\ref{lem:subst} for $n\le3$ by enumerating all subtrees and contexts of
the finite languages. (vi) $L(\B_h(K(G,h)))=L$ for $L_n,L_n^-$ ($n\le3$,
also for random supersets of $K$) and, by an exact subset construction, for
twelve infinite languages $h^{-1}(F)$ over affine observers. (vii)
Proposition~\ref{prop:tight} for all coprime $2\le q\le7$, $1\le m\le8$.
(viii) The failures in Remark~\ref{rem:g} by enumeration ($n\le3$ for (i);
for (ii) the stated witnesses were also checked by hand). (ix)
Lemmas~\ref{lem:marker-grammar} and~\ref{lem:marker-subst} for $n\le4$
by enumerating all subtrees and contexts ($\size{M_4}=1806$), the
reconstruction of $M_n$ and $M_n^-$ by $\B_{h_\land}$, and the values of
$\theta$ and $\tau$ for $n\le12$. (x) Lemma~\ref{lem:role} on 723 random
acyclic grammars satisfying (D) and (R), all of whose languages were
substitutable. (xi) For all eight non-affine operations, the families of
Theorem~\ref{thm:dichotomy} (built through the symmetries $\pi,\mu$):
conditions (D) and (R), substitutability of $L(G_n)$ and of the filtered
language for $n\le4$, uniqueness and size of the rare tree, and $\theta$
for $n\le10$.

\begin{thebibliography}{99}
\bibitem{BlumBlum1975}
L.~Blum and M.~Blum.
\newblock Toward a mathematical theory of inductive inference.
\newblock {\em Information and Control}, 28(2):125--155, 1975.

\bibitem{ClarkEyraud2007}
A.~Clark and R.~Eyraud.
\newblock Polynomial identification in the limit of substitutable
context-free languages.
\newblock {\em Journal of Machine Learning Research}, 8:1725--1745, 2007.

\bibitem{BesombesMarion2007}
J.~Besombes and J.-Y. Marion.
\newblock Learning tree languages from positive examples and membership
queries.
\newblock {\em Theoretical Computer Science}, 382:183--197, 2007.

\bibitem{CKKY2016}
A.~Clark, M.~Kanazawa, G.~M. Kobele, and R.~Yoshinaka.
\newblock Distributional learning of some nonlinear tree grammars.
\newblock {\em Fundamenta Informaticae}, 2016.
\newblock doi:10.3233/FI-2016-1391.

\bibitem{Fernau2007}
H.~Fernau.
\newblock Learning tree languages from text.
\newblock {\em RAIRO -- Theoretical Informatics and Applications}, 2007.

\bibitem{GeroldingerHalterKoch2006}
A.~Geroldinger and F.~Halter-Koch.
\newblock {\em Non-Unique Factorizations: Algebraic, Combinatorial and
Analytic Theory}.
\newblock Chapman \& Hall/CRC, 2006.

\bibitem{Gold1967}
E.~M. Gold.
\newblock Language identification in the limit.
\newblock {\em Information and Control}, 10(5):447--474, 1967.

\bibitem{KasprzikYoshinaka2011}
A.~Kasprzik and R.~Yoshinaka.
\newblock Distributional learning of simple context-free tree grammars.
\newblock In {\em Algorithmic Learning Theory (ALT 2011)}, LNCS 6925.
\newblock Springer, 2011.
\newblock doi:10.1007/978-3-642-24412-4\_31.

\bibitem{KuriyamaTCS1}
T.~Kuriyama.
\newblock Distributional learning of context-free languages under fixed
finite-semigroup typing.
\newblock Manuscript under review.

\bibitem{KuriyamaClass}
T.~Kuriyama.
\newblock Which fixed typings give polynomial characteristic data? {A}
classification for substitutable context-free languages.
\newblock Manuscript in preparation.

\bibitem{LopezSempereGarcia2004}
D.~L\'opez, J.~M. Sempere, and P.~Garc\'ia.
\newblock Inference of reversible tree languages.
\newblock {\em IEEE Transactions on Systems, Man, and Cybernetics, Part B},
34(4):1658--1665, 2004.

\bibitem{Yoshinaka2015}
R.~Yoshinaka.
\newblock General perspective on distributionally learnable classes.
\newblock In {\em Proceedings of the 14th Meeting on the Mathematics of
Language (MoL 2015)}, pages 87--98, 2015.
\newblock doi:10.3115/v1/W15-2308.
\end{thebibliography}
\end{document}
```

---

# 付録：実験出力（stdout）

## results/exp_dichotomy.stdout.txt
```
(0, 0, 0) AND {'n=1': (3, 5), 'n=2': (7, 13), 'n=3': (11, 29), 'n=4': (15, 61), 'n=5': (19, 125), 'n=6': (23, 253), 'n=7': (27, 509), 'n=8': (31, 1021), 'n=9': (35, 2045), 'n=10': (39, 4093)}
(0, 0, 1) NAND {'n=1': (5, 5), 'n=2': (11, 13), 'n=3': (19, 29), 'n=4': (27, 61), 'n=5': (35, 125), 'n=6': (43, 253), 'n=7': (51, 509), 'n=8': (59, 1021), 'n=9': (67, 2045), 'n=10': (75, 4093)}
(0, 1, 0) ANDNOT {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(0, 1, 1)  {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(1, 0, 0)  {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(1, 0, 1)  {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(1, 1, 0)  {'n=1': (5, 5), 'n=2': (11, 13), 'n=3': (19, 29), 'n=4': (27, 61), 'n=5': (35, 125), 'n=6': (43, 253), 'n=7': (51, 509), 'n=8': (59, 1021), 'n=9': (67, 2045), 'n=10': (75, 4093)}
(1, 1, 1)  {'n=1': (3, 5), 'n=2': (7, 13), 'n=3': (11, 29), 'n=4': (15, 61), 'n=5': (19, 125), 'n=6': (23, 253), 'n=7': (27, 509), 'n=8': (31, 1021), 'n=9': (35, 2045), 'n=10': (39, 4093)}
all 8 non-affine ops: role conditions, substitutability (n<=3 exhaustive), unique rare tree of size 2^(n+2)-3, theta<=8n-5 (n<=10)
2026-12-05T22:22:30+09:00
Python 3.13.18
```

## results/exp_learning.stdout.txt
```
E3 2-element family {'n': 0, '|L_n|': 2, 'L_n untyped-substitutable': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'L_n^- h_xor-subst': True, 'theta(G_L)': 1, 'tau(G_L,h_and)': 1, 'theta(G_L^-)': 1, 'rules(G_L),rules(G_L^-)': (2, 3)}
E3 2-element family {'n': 1, '|L_n|': 6, 'L_n untyped-substitutable': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'L_n^- h_xor-subst': True, 'theta(G_L)': 2, 'tau(G_L,h_and)': 3, 'theta(G_L^-)': 2, 'rules(G_L),rules(G_L^-)': (4, 8)}
E3 2-element family {'n': 2, '|L_n|': 42, 'L_n untyped-substitutable': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'L_n^- h_xor-subst': False, 'theta(G_L)': 3, 'tau(G_L,h_and)': 7, 'theta(G_L^-)': 3, 'rules(G_L),rules(G_L^-)': (6, 13)}
E3 2-element family {'n': 3, '|L_n|': 1806, 'L_n untyped-substitutable': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'L_n^- h_xor-subst': False, 'theta(G_L)': 4, 'tau(G_L,h_and)': 15, 'theta(G_L^-)': 4, 'rules(G_L),rules(G_L^-)': (8, 18)}
E3 3-element family {'n': 0, '|T_n| (3-element family)': 2, 'T_n h3-subst': True, 'T_n^- h3-subst': True, 'T_n untyped-subst': True}
E3 3-element family {'n': 1, '|T_n| (3-element family)': 5, 'T_n h3-subst': True, 'T_n^- h3-subst': True, 'T_n untyped-subst': False}
E3 3-element family {'n': 2, '|T_n| (3-element family)': 26, 'T_n h3-subst': True, 'T_n^- h3-subst': True, 'T_n untyped-subst': False}
E3 3-element family {'n': 3, '|T_n| (3-element family)': 677, 'T_n h3-subst': True, 'T_n^- h3-subst': True, 'T_n untyped-subst': False}
E3 AND/XOR family {'n': 1, 'AND/XOR family |L|': 5, 'and-subst': False, 'xor-subst': False, 'and-witness': "(('f', ('b',), ('a',)), ('a',), 0)"}
E3 AND/XOR family {'n': 2, 'AND/XOR family |L|': 26, 'and-subst': False, 'xor-subst': False, 'and-witness': "(('f', ('f', ('b',), ('a',)), ('f', ('b',), ('a',))), ('a',), 0)"}
E3 AND/XOR family {'n': 3, 'AND/XOR family |L|': 677, 'and-subst': False, 'xor-subst': False, 'and-witness': "(('f', ('f', ('a',), ('a',)), ('f', ('a',), ('f', ('a',), ('a',)))), ('f', ('a',), ('a',)), 0)"}
E4 {'target': 'L_0 (h_and)', 'theta': 1, 'tau': 1, 'refined_states N': 2, 'refined_rules P': 2, '#K': 2, '||K||': 2, 'bound (N+P)N(1+r tau)': 8, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 2, 'time_s': 0.0001, '5 random supersets ok': True, 'b_n in K': True}
E4 {'target': 'L_0^- (h_and)', 'theta': 1, 'tau': 1, 'refined_states N': 1, 'refined_rules P': 1, '#K': 1, '||K||': 1, 'bound (N+P)N(1+r tau)': 2, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 1, 'time_s': 0.0, '5 random supersets ok': True}
   B((K\{b_n}) u K^-) == L_n^- : True
E4 {'target': 'L_1 (h_and)', 'theta': 2, 'tau': 3, 'refined_states N': 4, 'refined_rules P': 8, '#K': 6, '||K||': 16, 'bound (N+P)N(1+r tau)': 336, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 4, 'time_s': 0.0001, '5 random supersets ok': True, 'b_n in K': True}
E4 {'target': 'L_1^- (h_and)', 'theta': 2, 'tau': 3, 'refined_states N': 4, 'refined_rules P': 9, '#K': 5, '||K||': 13, 'bound (N+P)N(1+r tau)': 364, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 3, 'time_s': 0.0002, '5 random supersets ok': True}
   B((K\{b_n}) u K^-) == L_n^- : True
E4 {'target': 'L_2 (h_and)', 'theta': 3, 'tau': 7, 'refined_states N': 6, 'refined_rules P': 14, '#K': 10, '||K||': 46, 'bound (N+P)N(1+r tau)': 1800, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 6, 'time_s': 0.0002, '5 random supersets ok': True, 'b_n in K': True}
E4 {'target': 'L_2^- (h_and)', 'theta': 3, 'tau': 7, 'refined_states N': 7, 'refined_rules P': 21, '#K': 13, '||K||': 62, 'bound (N+P)N(1+r tau)': 2940, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 5, 'time_s': 0.0004, '5 random supersets ok': True}
   B((K\{b_n}) u K^-) == L_n^- : True
E4 {'target': 'L_3 (h_and)', 'theta': 4, 'tau': 15, 'refined_states N': 8, 'refined_rules P': 20, '#K': 14, '||K||': 100, 'bound (N+P)N(1+r tau)': 6944, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 8, 'time_s': 0.0004, '5 random supersets ok': True, 'b_n in K': True}
E4 {'target': 'L_3^- (h_and)', 'theta': 4, 'tau': 15, 'refined_states N': 10, 'refined_rules P': 33, '#K': 21, '||K||': 161, 'bound (N+P)N(1+r tau)': 13330, 'hyp finite': True, 'L(B(K))==L': True, 'hyp classes': 7, 'time_s': 0.0015, '5 random supersets ok': True}
   B((K\{b_n}) u K^-) == L_n^- : True
E4b {'Z_m': 3, 'F': [0, 1, 2], 'theta': 5, 'tau': 5, 'N': 6, 'P': 28, '#K': 25, '||K||': 174, 'L(B(K))==L (exact)': True, 'time_s': 0.0012}
E4b {'Z_m': 2, 'F': [0, 1], 'theta': 1, 'tau': 1, 'N': 4, 'P': 16, '#K': 14, '||K||': 40, 'L(B(K))==L (exact)': True, 'time_s': 0.0003}
E4b {'Z_m': 2, 'F': [0, 1], 'theta': 1, 'tau': 1, 'N': 4, 'P': 16, '#K': 14, '||K||': 40, 'L(B(K))==L (exact)': True, 'time_s': 0.0003}
E4b {'Z_m': 4, 'F': [1, 2, 3], 'theta': 3, 'tau': 3, 'N': 5, 'P': 25, '#K': 22, '||K||': 93, 'L(B(K))==L (exact)': True, 'time_s': 0.0008}
E4b {'Z_m': 2, 'F': [0, 1], 'theta': 1, 'tau': 1, 'N': 4, 'P': 16, '#K': 14, '||K||': 43, 'L(B(K))==L (exact)': True, 'time_s': 0.0004}
E4b {'Z_m': 3, 'F': [0, 2], 'theta': 2, 'tau': 2, 'N': 5, 'P': 23, '#K': 20, '||K||': 92, 'L(B(K))==L (exact)': True, 'time_s': 0.0007}
E4b {'Z_m': 2, 'F': [1], 'theta': 1, 'tau': 1, 'N': 3, 'P': 11, '#K': 9, '||K||': 27, 'L(B(K))==L (exact)': True, 'time_s': 0.0003}
E4b {'Z_m': 4, 'F': [0, 3], 'theta': 3, 'tau': 3, 'N': 6, 'P': 33, '#K': 29, '||K||': 193, 'L(B(K))==L (exact)': True, 'time_s': 0.0014}
E4b {'Z_m': 2, 'F': [1], 'theta': 1, 'tau': 1, 'N': 3, 'P': 13, '#K': 11, '||K||': 33, 'L(B(K))==L (exact)': True, 'time_s': 0.0003}
E4b {'Z_m': 3, 'F': [1, 2], 'theta': 3, 'tau': 3, 'N': 5, 'P': 24, '#K': 21, '||K||': 102, 'L(B(K))==L (exact)': True, 'time_s': 0.0007}
E4b {'Z_m': 2, 'F': [0, 1], 'theta': 1, 'tau': 1, 'N': 2, 'P': 8, '#K': 7, '||K||': 16, 'L(B(K))==L (exact)': True, 'time_s': 0.0002}
E4b {'Z_m': 2, 'F': [1], 'theta': 1, 'tau': 1, 'N': 3, 'P': 12, '#K': 10, '||K||': 34, 'L(B(K))==L (exact)': True, 'time_s': 0.0003}
2026-12-05T21:55:15+09:00
Python 3.13.18
Linux x86_64
```

## results/exp_marker.stdout.txt
```
{'n': 1, '|L_n|': 2, '|beta_n|': 5, 'L_n untyped-subst': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'theta(G)': 3, 'theta(G^-)': 3, 'tau(G,h_and)': 5, 'rules(G),rules(G^-)': (6, 4), 'nts(G),nts(G^-)': (5, 4), 'L(B(K))==L': True, 'L(B(K^-))==L^-': True, 'L_n^- h_xor-subst': True}
{'n': 2, '|L_n|': 6, '|beta_n|': 13, 'L_n untyped-subst': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'theta(G)': 7, 'theta(G^-)': 7, 'tau(G,h_and)': 13, 'rules(G),rules(G^-)': (9, 11), 'nts(G),nts(G^-)': (7, 8), 'L(B(K))==L': True, 'L(B(K^-))==L^-': True, 'L_n^- h_xor-subst': False}
{'n': 3, '|L_n|': 42, '|beta_n|': 29, 'L_n untyped-subst': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'theta(G)': 11, 'theta(G^-)': 11, 'tau(G,h_and)': 29, 'rules(G),rules(G^-)': (12, 18), 'nts(G),nts(G^-)': (9, 12), 'L(B(K))==L': True, 'L(B(K^-))==L^-': True, 'L_n^- h_xor-subst': False}
{'n': 4, '|L_n|': 1806, '|beta_n|': 61, 'L_n untyped-subst': True, 'L_n h_and-subst': True, 'L_n^- h_and-subst': True, 'theta(G)': 15, 'theta(G^-)': 15, 'tau(G,h_and)': 61, 'rules(G),rules(G^-)': (15, 25), 'nts(G),nts(G^-)': (11, 16), 'L(B(K))==L': True, 'L(B(K^-))==L^-': True, 'L_n^- h_xor-subst': False}
n=5..12: theta = 4n-1 (both grammars), tau = 2^(n+2)-3 verified
2026-12-05T22:14:32+09:00
Python 3.13.18
```

## results/exp_representatives.stdout.txt
```
E1 solver vs brute force: 756 pairs, mismatches = 0
E2a AND/XOR closed forms verified for n=0..12
E2b Theorem A bound tests: [{'group': 'Z2', 'kappa': 2, 'instances': 226, 'max_tau_over_bound': 0.6667}, {'group': 'Z3', 'kappa': 3, 'instances': 222, 'max_tau_over_bound': 0.5263}, {'group': 'Z4', 'kappa': 4, 'instances': 218, 'max_tau_over_bound': 0.3077}, {'group': 'Z2x2', 'kappa': 3, 'instances': 219, 'max_tau_over_bound': 0.52}, {'group': 'Z5', 'kappa': 5, 'instances': 219, 'max_tau_over_bound': 0.2381}, {'group': 'Z2x3', 'kappa': 6, 'instances': 219, 'max_tau_over_bound': 0.1875}, {'group': 'S3', 'kappa': 6, 'instances': 205, 'max_tau_over_bound': 0.1875}] violations = 0
E2c: every non-affine binary op: gadget family tau >= 2^n verified n=1..10
   (0, 0, 0, 1) (10, 24, 13, 1, 2047)
   (0, 0, 1, 0) (10, 44, 33, 5, 4093)
   (0, 1, 0, 0) (10, 44, 33, 5, 4093)
   (0, 1, 1, 1) (10, 24, 13, 1, 2047)
   (1, 0, 0, 0) (10, 54, 43, 7, 6139)
   (1, 0, 1, 1) (10, 54, 43, 7, 6139)
   (1, 1, 0, 1) (10, 54, 43, 7, 6139)
   (1, 1, 1, 0) (10, 44, 33, 5, 4093)
E2d S3 commutator family (n,theta,tau): [(1, 1, 3), (2, 1, 5), (3, 1, 7), (4, 1, 9), (5, 1, 11), (6, 1, 13), (7, 1, 15), (8, 1, 17), (9, 1, 19), (10, 1, 21), (11, 1, 23)]
2026-12-05T21:53:53+09:00
Python 3.13.18
```

## results/exp_role_lemma.stdout.txt
```
(0, 0, 0) AND {'n=1': (3, 5), 'n=2': (7, 13), 'n=3': (11, 29), 'n=4': (15, 61), 'n=5': (19, 125), 'n=6': (23, 253), 'n=7': (27, 509), 'n=8': (31, 1021), 'n=9': (35, 2045), 'n=10': (39, 4093)}
(0, 0, 1) NAND {'n=1': (5, 5), 'n=2': (11, 13), 'n=3': (19, 29), 'n=4': (27, 61), 'n=5': (35, 125), 'n=6': (43, 253), 'n=7': (51, 509), 'n=8': (59, 1021), 'n=9': (67, 2045), 'n=10': (75, 4093)}
(0, 1, 0) ANDNOT {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(0, 1, 1)  {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(1, 0, 0)  {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(1, 0, 1)  {'n=1': (3, 5), 'n=2': (5, 13), 'n=3': (7, 29), 'n=4': (9, 61), 'n=5': (11, 125), 'n=6': (13, 253), 'n=7': (15, 509), 'n=8': (17, 1021), 'n=9': (19, 2045), 'n=10': (21, 4093)}
(1, 1, 0)  {'n=1': (5, 5), 'n=2': (11, 13), 'n=3': (19, 29), 'n=4': (27, 61), 'n=5': (35, 125), 'n=6': (43, 253), 'n=7': (51, 509), 'n=8': (59, 1021), 'n=9': (67, 2045), 'n=10': (75, 4093)}
(1, 1, 1)  {'n=1': (3, 5), 'n=2': (7, 13), 'n=3': (11, 29), 'n=4': (15, 61), 'n=5': (19, 125), 'n=6': (23, 253), 'n=7': (27, 509), 'n=8': (31, 1021), 'n=9': (35, 2045), 'n=10': (39, 4093)}
all 8 non-affine ops: role conditions, substitutability (n<=3 exhaustive), unique rare tree of size 2^(n+2)-3, theta<=8n-5 (n<=10)
role lemma random test: grammars satisfying (D) and (R): 723 non-substitutable: 0
n=4 (0, 0, 0) AND |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
n=4 (0, 0, 1) NAND |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
n=4 (0, 1, 0) ANDNOT |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
n=4 (0, 1, 1) ANDNOT |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
n=4 (1, 0, 0) ANDNOT |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
n=4 (1, 0, 1) ANDNOT |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
n=4 (1, 1, 0) NAND |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
n=4 (1, 1, 1) AND |L|=1806 subst=True L^- subst=True #rare=1 minrare=61
2026-12-05T22:22:30+09:00
Python 3.13.18
```

## results/exp_round1b.stdout.txt
```
tightness family verified for 31 (q,m) pairs: theta=m, (q-1)m+1 <= tau <= qm, mu=mq
f(x,a)-padding n=1: h_and-substitutable=True, #violating pairs=0
f(x,a)-padding n=2: h_and-substitutable=False, #violating pairs=1
f(x,a)-padding n=3: h_and-substitutable=False, #violating pairs=2
b-depth-n language n=1 (size<=9 slice): violations found=40, example=[(('f', ('a',), ('f', ('a',), ('a',))), ('a',), 0)]
b-depth-n language n=2 (size<=9 slice): violations found=31, example=[(('f', ('f', ('b',), ('f', ('a',), ('f', ('a',), ('a',)))), ('a',)), ('f', ('a',), ('f', ('a',), ('a',))), 0)]
2026-12-05T22:09:46+09:00
Python 3.13.18
```
