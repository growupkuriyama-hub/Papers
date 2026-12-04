# 05 既知の障壁（O1–O4）と P★★ の反例

## O1. 安価な上書き（cheap override）[PROVED IN THIS RUN]

**Setting.** A rule language ℒ with a prefix-free cost |·| and semantics ⟦p⟧ : X → Y (X = source sentences with the learner's parse, Y = output, e.g. the selected auxiliary position). A learner's total description is |G| + Σ_c |p_c| + (data cost given the model), where G is a grammar shared by all constructions and p_c the rule of construction c. Training inputs T ⊆ X; diagnostic region D ⊆ X with D ∩ T = ∅.

**Lemma O1.0 (shared-component cancellation).** If two models M = (G, (p_c)) and M′ = (G, (p′_c)) differ only in the rule of the target construction t, and ⟦p_t⟧ = ⟦p′_t⟧ on T_t, then the total descriptions of all training data (all constructions) differ exactly by |p′_t| − |p_t|.
*Proof.* G and every p_c (c ≠ t) are identical, so their costs and the data costs of every other construction coincide; the data cost of construction t depends only on the predictions on T_t, which coincide. ∎

**Theorem M (bounded margin).** Suppose ℒ has a conditional constructor with |if(r, q, p)| ≤ |r| + |q| + |p| + c_if for predicate programs r. Let p_H compute τ_H and let R ⊆ D be decided by some r with R ≠ ∅, and q any rule with ⟦q⟧ ≠ τ_H on R. Then if(r, q, p_H) is consistent with every training set disjoint from R, deviates from τ_H on R, and
  min{|p| : p consistent with T, ⟦p⟧ ≠ τ_H somewhere} − min{|p| : ⟦p⟧ = τ_H} ≤ |r| + |q| + c_if.
*Proof.* ⟦if(r,q,p_H)⟧ = τ_H off R ⊇ T-compatible region and = ⟦q⟧ on R. Apply the size bound and Lemma O1.0. ∎

**Corollaries.**
- (M1) **Ω(n) の MDL ギャップは不可能**：D と q（たとえば「主語が助動詞を含む」と「最初の助動詞」）が n に依存しない費用で書けるなら、すべての誤汎化に対する優位は定数 |r| + |q| + c_if 以下。補助構文のデータは Lemma O1.0 によりこの差に**一切寄与しない**。
- (M2) **表面条件だけで切り替えられる**：𝔉 では D = 「3 語目が who」（主語関係節が必ず who で始まるので）。有限状態の述語 1 個で悪い切替ができる。
- (M3) **差が増えるのは直接例のときだけ**：訓練が D の一部 S を含むと、R は S を避けねばならない。S が「深さ ≤ d の複雑主語」なら R = 「深さ > d」が使え、費用は d の符号長（例えば Elias γ で 2⌊log₂ d⌋ + 1）。よって差は高々 O(log d) で、直接例の**量**ではなく**経験の境界の記述量**で決まる。

**範囲**：上界は一般。下界（差がちょうどこの量になること）は言語に依存し、`06` の DSL では正確に計算した（定理 D の差はちょうど 1 トークン、上書きプログラム `IF CX FIRST DAUGHTER Aux` は 5 トークンで最良の逸脱ではない）。

## O2. 符号依存性 [PROVED IN THIS RUN, DSL 内]

`06` 定理 D の結論は、トークン費用 c(·) について次の閾値で反転する：
- DSL_dom で H が唯一の最小になる ⇔ c(DAUGHTER) + c(Aux) < min{ c(AFTER) + c(Adv) + c(FIRST), [他の 3 トークン以上の整合プログラムの費用] }。一様費用では 2 < 3。
- c(DAUGHTER) を大きくすれば（支配による指定を「高価な記法」にすれば）DSL_dom でも混合規則が選ばれ、線形型の誤りを予測する。

符号は結果を見てから選んでいない（`08` §0 に事前固定した一様費用）。それでも結論は符号の一つの特徴、すなわち**支配による指定が原始的か**に依存する。これは「符号を変えると何でも起きる」という一般論ではなく、反転を起こす符号の特徴を一つに特定したもの。

## O3. 尤度同一性 [PROVED（Lemma O1.0 の帰結）]

共有文法 G を共有する二つのモデルは、目標規則が訓練入力で一致する限り、全構文のデータに同じ尤度を与える。構文の数を増やしても、増えた構文が**目標規則の訓練入力の範囲を広げない**限り障壁は残る。観測分布が異なりうるのは、(i) 同じ位置指定規則を**共有する**別構文（付加疑問・否定・省略など）が複雑主語を含む場合、(ii) 目標構文自身の非診断データが別の規則を否定する場合（前置副詞節、補文述語）。(ii) が今回の主結果の入口（`06`）。

## O4. 合理的関数の近道 [部分的]

**Lemma O4.1 (outputs determine positions) [PROVED].** In 𝔉 and 𝔉⁺, for any declarative x and distinct Aux positions i ≠ j, front(x, i) ≠ front(x, j). Hence any function computing the correct question strings determines the main-Aux position.
*Proof.* If x = u a v a′ z with i, j the two positions, front(x, i) = a u v a′ z and front(x, j) = a′ u a v z. If a ≠ a′ the first letters differ. If a = a′, equality forces u v a z = u a v z, i.e. v a = a v, so v ∈ a*; but in 𝔉⁺ two auxiliaries are never adjacent and any factor between them contains a non-Aux token. ∎

**未解決**：正則分離（主節位置に印をつけた語と他の位置に印をつけた語を、約束領域 L(S) 上で正則言語が分離できるか）。局所窓の族は Round 2 命題 W で排除済み。Lemma O4.1 は「出力の正しさ ⇒ 位置の決定」を与えるが、二方向変換器の**グラフ**は有理関係とは限らないため、「正則関数が正しい ⇒ 正則分離器が存在」は直ちには従わない（O4 の注意どおり）。今回は主張しない。

## P★★ の反例案の検査 [COUNTEREXAMPLE（受理）]

ChatGPT 案：新語 z と W → NP | z を導入し、NP の外部使用位置（主語・目的語・目的語関係節の主語）をすべて W に置換し、NP → NP RC など内部は NP のまま。
- 錨づけ：Y₀ = {the N} の出現は依然 NP 節点（NP は W の娘）→ 保存。
- 外装（補文・等位）：変化なし → 保存。
- 分離 φ：φ(z) = 0 とすれば保存。
- しかし z は Y₀ の全外部文脈を満たすので z ∈ C†、z ∉ L(NP)。よって P★★(iii) の「C† = L(N)」は偽。正しくは C† は**分布的に最大の範疇**（ここでは L(W)）を与える。

結論：著者が選んだ非終端記号と分布的範疇は同一視できない。定理 A（𝔉 に固定）は影響を受けないが、一般化するなら N を「Ctx(Y₀) の Galois 閉包」として定義し直す必要がある。今回はこれ以上追わない（依頼書 §1.4）。
