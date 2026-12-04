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
