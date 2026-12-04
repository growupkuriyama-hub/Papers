# 04 T1：構文横断的移送の定理（主結果）

## 0. 結論

文法族 𝔉 で、名詞句範疇 X は
- **文頭の文脈だけ**からは（何個集めても）決まらない。補文の外装 "the N can say that the N′" と等位の外装 "the N can swim and the N′" が必ず紛れ込む。
- **文末の文脈だけ**からも決まらない。等位の外装 "the N′ and the N can swim" が必ず紛れ込む。
- **文頭の文脈 1 つと文末の文脈 1 つ**で、ちょうど X に決まる（∀ 合成のとき）。
- 決まった X を参照する疑問文規則は、任意の深さの複雑主語（中央埋め込みを含む）で主節助動詞の前置（H）を与える。

つまり「二つの補助位置はそれぞれ単独では不足、合わせて十分」という明示的な無限族である。ただしこれは、規則形式 B1、∀ 合成 B2、共有 B3 という**バイアスを特定した結果**であり、それらを経験から導いたものではない（`03`, `05`）。

## 1. 補題 [PROVED IN THIS RUN]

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

## 2. 定理 A [PROVED IN THIS RUN]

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

## 3. 変種の結果

**Proposition P (pooling semantics) [PROVED IN THIS RUN].** (i) (C₁ ∪ C₂)† = C₁† ∩ C₂†: under ∀ semantics, pooling constructions can only shrink the category. (ii) Under ∃ semantics the class of y with respect to C₁ ∪ C₂ contains its classes with respect to C₁ and to C₂. (iii) In 𝔉, under ∃ semantics with INIT ∪ FIN, the class of the N contains both e and k_F (e shares (ε, a v_i) with the N₂-strings; k_F shares (the N₀ a v_t, ε)). So **a substitution learner gets strictly worse as constructions are added, a concept learner strictly better**.
*Proof.* (i) is the definition of C†. (ii) is monotonicity of transitive closure under adding edges. (iii) e·a v_i = the N₁ a v_c that the N₂ a v_i ∈ L and the N₂ a v_i ∈ L; the N₀ a v_t k_F ∈ L and the N₀ a v_t the N₂ ∈ L. ∎

有限標本での確認（`06` Exp2、3 seed 合計、m = 3000）：∃ 学習器は文頭＋文末で E = 12, K = 72、全文脈で E = 12, K = 72, OTHER = 44。∀ 学習器（観測のみ・MQ つき）は文頭＋文末で非 NP の受理 0。

**Proposition C (negative transfer by an incomplete construction) [PROVED IN THIS RUN].** In 𝔉 + POSS, c_P = (ε, 's N a v_i) ∈ Ctx(Y₀) and no u ∈ X with |u| > 2 satisfies u·'s N a v_i ∈ L. Hence for every C ∋ c_P, C† ∩ X = Y₀ and Q[C†] contains no complex subject at all.
*Proof.* "'s" is introduced only by Poss → the N 's, which must occupy the first three tokens of an S; for |u| > 2 the token "'s" is not in third position. ∎
（Lemma 1 はここで破れる：Poss 内の "the N" は NP 節点ではない。）

**Proposition X (safety depends on extraction) [EXPERIMENT ONLY + sketch].** In core 𝔉, the closure over the subject-of-object-relative contexts (l ending in who, r beginning with Aux Vt) equals X on the enumerated range; in 𝔉 + LDX it contains e. *Sketch:* with LDX, "the N₀ who · e · a v_t …" matches RC → who NP Aux Vc that NP Aux Vt.

**Proposition I (a single two-sided position suffices) [EXPERIMENT ONLY].** In 𝔉 + PUT, the closure over the four contexts (… put, in …) of Y₀ equals X on the enumerated range, while INIT and FIN still overgeneralize.

## 4. 規則形式と線形規則

**Proposition L (B1 is not learned) [PROVED IN THIS RUN].** Let 𝔉_L be the world with the same declarative language and usage as 𝔉 whose questions are formed by fronting the first Aux. On simple-subject questions τ_H = τ_L, and the auxiliary (declarative) data are identically distributed, so the data of Theorem A cannot distinguish 𝔉 from 𝔉_L; any learner that produces Q* in 𝔉 produces wrong questions in 𝔉_L (Round 1, Theorem C, with ρ = rate of complex-subject questions).
*Proof.* Round 1 Lemma TV applies verbatim: complex-subject questions are the only observations whose laws differ, and their H-forms and L-forms are disjoint. ∎

## 5. 定理 A が言っていること・いないこと

- 言っていること：B1–B3 を仮定すれば、目標構文（疑問文）の直接例が一切なくても、平叙文の**二つの端**（文頭・文末）の分布的証拠の ∀ 合成から、構造依存の一般化が任意の深さで正しく決まる。どちらか一方の端だけでは、それぞれ固有の誤り（補文の外装の E 型、等位の外装の K 型）が必ず出る。
- 言っていないこと：B1–B3 が経験から獲得されること。共有 B3 は複雑主語が現れるまで検証不能（`05` 命題 T2a）。
