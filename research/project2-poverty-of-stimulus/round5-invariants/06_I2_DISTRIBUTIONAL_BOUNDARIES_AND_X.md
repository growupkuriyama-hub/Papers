# 06 I2：境界の分布的同定と仮定 X

## 0. 結論

- **定理 X [PROVED IN THIS RUN]**：𝔄⁺ の名詞句言語（数の一致を無視したもの）は、名詞句の bigram・開始語・終了語で決まる 2-局所言語と、重み w* の釣り合い条件（和 0、接頭辞和 ≤ 0）の**共通部分にちょうど等しい**。したがって、正しい重みがあれば、bigram を網羅する有限の正例（44 個の語の bigram）から、**未経験の深さを含む名詞句言語全体**が決まる。
- **定理 Q [PROVED IN THIS RUN]**：w*、定理 X の名詞句クラス、述語クラス、疑問文と平叙文の共有テンプレートのもとで、主語が助動詞を含む疑問文は H の形だけが生成され、L は生成されない。L の除外には「that の直後に Pred が来ない」という 2-局所の事実で足りる。
- **述語クラスでは同じ方法が失敗する [COUNTEREXAMPLE]**：that の補文用法と関係詞用法の重複、Pred が名詞句の末尾と述語の頭を兼ねることのため、述語言語は「k ≤ 3 の局所言語 ∩ 一つの加法的カウンタ」でも「∩ 二つの独立した型付きカウンタ」でも表せない。入れ子の**型**（どの開き手がどの閉じ手と対応するか）が要る。
- 仮定 X（Round 4）は、𝔄⁺ の**名詞句については**「w* と bigram の網羅」に置き換わった。ただし w* の選択は `05` で未解決のまま。

## 1. 四つの命題の依存関係

| 命題 | 内容 | 状態 |
|---|---|---|
| (1) 境界 | 平叙文の主節 Agr の位置 | w* があれば補題 I0.2 [PROVED]。w* の学習は未解決（`05`） |
| (1)⇒(2) 充填部 | 観測された文から正しい主語・目的語の充填部を抽出 | w* と文の型の手掛かり（文頭語・文末記号）で [PROVED]（DECL は最初の正到達点の左、OBJ/EXIST は右） |
| (2)⇒(3) 無限の NP 言語 | 未観測の深さでの生成と非所属 | 定理 X ＋ bigram の網羅（特徴標本）で [PROVED]。網羅が欠けると過少生成（実験：深さ 1 の訓練では 12 個の bigram が欠け、深さ 4 の名詞句の 918/2,997 を生成できない） |
| (3)⇒(4) Q で H を生成し L を除外 | 疑問文の枠での出現 | 共有テンプレート（B_U）と述語クラスのもとで定理 Q [PROVED]。C の除外は Round 4 定理 R（統計的） |

## 2. 定理 X（English）

Let Σ_NP = {the} ∪ N ∪ P ∪ {that} ∪ Agr ∪ Pred ∪ {saw}. Let (St, En, B) be the sets of first letters, last letters and bigrams of L(NP) (number-neutral: L(NP)↓ is the NP language of 𝔄⁺ with the subject-relative agreement dropped). Concretely St = {the}, En = N ∪ Pred ∪ {saw}, and B consists of: the→N; N→P ∪ {that, saw}; P→the; that→{the} ∪ Agr; Agr→Pred; Pred→P ∪ {that, saw}; saw→P ∪ {that, saw} (44 word bigrams for the experimental lexicon). Let Loc = {u ∈ Σ⁺ : u₁ ∈ St, u_|u| ∈ En, all bigrams of u in B} and Bal = {u : w*(u) = 0, π_i(u) ≤ 0 for all i}.

**Theorem X.** L(NP)↓ = Loc ∩ Bal.
*Proof.* (⊆) Every NP is in Loc by definition of (St, En, B), and in Bal by Lemma I0.1(a).
(⊇) Let u ∈ Loc ∩ Bal. Group the letters into atoms. Since the only bigram from "the" is the→N, every "the" is followed by a noun: atom 𝔟 = the N (weight 0). Since the only bigram into Agr is that→Agr, and the only one out of Agr is Agr→Pred, every Agr sits in a triple: atom ρ = that Agr Pred (weight 0). Every other "that" is followed by "the": atom h = that (weight −1). The other letters are P (weight 0) and saw (weight +1). We prove by induction on the number of h-atoms that every atom string satisfying (i) it starts with 𝔟, (ii) P and h are followed by 𝔟, (iii) it ends with 𝔟, ρ, saw or σ, (iv) the atom bigrams allowed by B, (v) the counter condition, is a derivation of NP. Here σ = h v saw with v ∈ L(NP)↓ is an object relative, treated like ρ.
- *No h.* By (v), there is no saw (only saw is positive, and the sum is 0). So u = 𝔟 X₁ … X_k with X_j ∈ {P 𝔟, ρ, σ}, and the left-branching derivation NP → NP PP | NP RC yields u.
- *Some h.* Take the rightmost h, at position p, and the first saw after it, at position q. It exists because π_p ≤ −1 and the final sum is 0, and only saw is positive. The infix v = u[p+1 .. q−1] contains no h and no saw. It starts with 𝔟 (by (ii)) and ends with a letter that may precede saw, i.e. N or Pred (by B), so v is an atom string of the base case: v ∈ L(NP)↓.
- Replace h v saw by σ. The letter before h is in {N, Pred, saw}, the same set that may precede ρ (both begin with that). The letter after saw is in P ∪ {that, saw} ∪ {end}, the same set that may follow ρ (whose last letter is Pred).
- The new string has the same total, and its prefix sums are a subset of those of u, since σ has weight 0 and the removed infix ends at the level where it started. So it satisfies (i)–(v) with one fewer h. By induction it is an NP derivation in which σ is a relative clause; hence u ∈ L(NP)↓. ∎

**Corollary X.1 (characteristic sample) [PROVED].** If the learner knows w* and has a finite set F of NP fillers whose start letters, end letters and bigrams cover (St, En, B), then Loc(F) ∩ Bal = L(NP)↓. One filler per bigram suffices (≤ 44 here; at the class level 14 class bigrams). The learner generates every NP of every depth and rejects every non-NP. Agreement inside subject relatives is not captured: "the keys that is red" is in Loc ∩ Bal (computation: 3,320 such strings of length ≤ 11).
*位置づけ*：2-局所（strictly 2-testable）言語は正例から極限同定できる [KNOWN：García–Vidal の k-testable の結果]。開き手と閉じ手が語として見える one-counter 言語は visibly one-counter 言語で、その能動学習には既知の結果がある [KNOWN：Neider & Löding 2010、所属質問と同値質問を使う]。定理 X の新しい点は、𝔄⁺ の名詞句がこの二つの単純な成分の交わりに**ちょうど**一致することと、その特徴標本の明示だけである。

**計算での確認**（`code/expX_xhat_output.txt`）：長さ 11 以下で Loc ∩ Bal の 12,636 文字列（深さ 2 の訓練、44 bigram）がすべて L(NP)↓ に入り、深さ 4 の名詞句 2,997 個がすべて Loc ∩ Bal に入った。

## 3. 定理 Q（English）

**Assumptions.** (A1) The learner holds w*. (A2) Its NP class is X̂ = Loc(F_NP) ∩ Bal with complete coverage (Corollary X.1). (A3) Its predicate class Ŷ is a superset of the predicates of the test questions. (A4) Shared template (bias B_U): questions are generated as Agr · X̂ · Ŷ · ?. The template is accepted because the training questions decompose this way (`11`: 296–298 of 300).

**Theorem Q.** For every DECL x = u a v . whose subject u contains a subject relative:
(a) the H question a u v ? is generated;
(b) the L question (first Agr fronted) is not generated, for any split of its body into X̂ · Ŷ, provided (that, p) is not a bigram of the NP fillers or of the predicate fillers (true in 𝔄⁺).
*Proof.* (a) u ∈ L(NP)↓ = X̂ and v ∈ Ŷ.
(b) The first Agr of x lies in the leftmost subject relative "that a₁ p" of u, because the main Agr follows u and every Agr inside an NP belongs to a subject relative. Fronting it leaves the factor "that p" in the body. In any split body = X·Y, X ends in a letter of En, which excludes that, so the factor lies inside X or inside Y. The bigram (that, p) occurs in neither class: within NPs, that is followed by the or Agr; within predicates, that occurs only as "think that" + the, or inside NPs. ∎
L の除外は加法的な情報では起こらない（命題 I0.3）。必要なのは順序の情報で、ここでは 2-局所の bigram 一つ。

## 4. 述語クラスでの失敗 [COUNTEREXAMPLE, 計算で発見し手で確認]

述語の充填部（平叙文の主節 Agr の右）から同じ方法で Ŷ = Loc ∩ Bal を作ると、L(VP) をはるかに超える（`code/expX_vp_output.txt`）。

| 表現 | 最小の反例 | 理由 |
|---|---|---|
| 2-局所 ∩ 一つのカウンタ | think that are here | (that, Agr) は名詞句内の主語関係節から来る bigram。補文の that の後でも許してしまう。和は 0、接頭辞和 ≤ 0 |
| 2-局所 ∩ 一つのカウンタ（深さ 3） | here of the boy | (Pred, P) は「関係節の Pred ＋ 前置詞句」の bigram。述語の頭の Pred の後でも許してしまう |
| 3-局所 ∩ 一つのカウンタ | think that the boy saw | 補文の that（Agr で閉じるべき）を、関係詞の that のように saw で閉じてしまう。カウンタは閉じ手の型を区別しない |
| 3-局所 ∩ 二つの独立な型付きカウンタ（関係詞：名詞の後の that ＋ the … saw、補文：think that … Agr） | think that the boy that the boy can see the boy saw | 二つのカウンタは入れ子の順序を見ない（関係節を開いたまま補文を閉じる） |

手による確認：たとえば "think that the boy saw" では、think 0、that −1、the 0、boy 0、saw +1 で、和は 0、接頭辞和 ≤ 0 になる。三つ組はすべて名詞句の内部（"… that the boy saw"）で観測されている。しかし L(VP) では think that の後に S0 = NP Agr VP が要るので、この文字列は述語ではない。

**命題 4.1（一つのカウンタでは不十分）[PROVED]**：w* の加法的カウンタと任意の k-局所制約（訓練から作るもの）では、k を固定する限り、"think that NP saw" と "N that NP saw" の閉じ方を区別できない。NP を長くすれば、think と saw の距離が k を超えるからである。区別には、開き手の型を閉じ手まで運ぶ記憶（型付きの入れ子 = 2 種以上の括弧の Dyck 言語）が要る。これは Chomsky–Schützenberger の表現 h(D_k ∩ R) の k ≥ 2 に対応する [KNOWN の枠組み]。**問題は、同じ語 that の二つの型を正例から学べるかどうか**である（`14`）。

## 5. 文法推論の注意

- 定理 X の網羅条件は、有限の正例が L(NP) の bigram をすべて含むという条件で、**正例の上の性質**である。Galois 閉包のような全称的な所属情報は使っていない。ただし w* の正しさは前提である。
- 所属質問は使っていない。
- 敵対的テスト（§5.3）の結果：主語関係節の is で誤分割するモデル → 最初の正到達点は主節 Agr（補題 I0.2）で、誤分割しない。H/L の Parikh 同値 → 2-局所で区別（定理 Q）。代名詞 z の付け替え（Round 2 P★★）→ z が名詞句の bigram を満たせば X̂ に入るので、分布的範疇は非終端記号名と一致しない、という Round 2 の結論は変わらない。saw の二役 → 補題 I0.1 は両方の用法で成り立つ。that の二役 → 名詞句では無害、述語では失敗（§4）。
