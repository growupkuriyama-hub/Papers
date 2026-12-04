# 05 I1：不変量を正例から学べるか

## 0. 結論

- 𝔄⁺ の正例（文字列のみ）から、アフィン不変量の空間は有理数で厳密に求まり、目標の重み w* はその中にある [PROVED（次元・基底は計算、包含は補題 I0.1）]。
- しかし空間には、**和が 1 の自然な保存則が少なくとも三つ**ある。節の数え上げ w*、名詞句の数え上げ v_I、述語の数え上げ v_R である。それぞれの「最初の正到達点」は別の位置を指す。どれを選ぶかは観測からは決まらず、**選択の偏り**が要る。
- 事前に固定した選択原理のうち、文末記号の重みを 0 にして L1 ノルム最小を取る S4 は、基本の語彙では w* を一意に選んだ。しかしこれは**語彙の大きさに依存する**。Agr クラスの語が多い（英語の定形動詞のように）と、誤った不変量を選ぶ [PROVED]。
- 事後に加えた分布的な原理 S5（境界の左右の文字列が文の型をまたいで共有される量を最大化）は、同点の勝者の中に誤った境界を含んだ [EXPERIMENT ONLY]。
- したがって I1 の答えは否定的である：**Parikh 不変量だけからは境界を決める重みは学べない。分布的な基準と結びつけても、今回の基準では一意にならない。**

## 1. 定式化（English）

Observation: finite sample T of strings (O0), each with an observable type cue g(x). Three regimes: T1 g = (first token, end mark); T2 g = end mark; T3 a single type. An affine invariant is (w, (b_g)) with w·P(x) = b_g for every x ∈ T of type g. Its space is the right kernel of the matrix of differences P(x) − P(y) over same-type pairs (b_g free).

**Lemma 1.1 (lexical constancy) [PROVED].** If the sample contains two sentences of the same type that differ only by replacing x with y, every invariant has w(x) = w(y).
*Proof.* Their difference is e_x − e_y. ∎
In 𝔄⁺ this forces equal weights on {is, are, can} (via "the key is red" / "the key can red" / "the keys are red" / "the keys can red" and the noun pair), on all nouns, on {here, red}, on {of, on}. **Agr の同一性も名詞の数の同一性も、学習者が知らなくても不変量の側から出てくる**（重みについてだけ）。

**Proposition 1.2 (the invariant space of 𝔄⁺, regime T3) [PROVED: basis computed exactly with sympy on 600 sentences; each basis vector verified to be an invariant of the grammar by the rule-by-rule check below].**
The space is 5-dimensional, spanned by
- e_end = [.] + [?] (b = 1): one end mark per utterance;
- w* (b = 1): clause counter, "finite verbs minus openers";
- v_N = Σ nouns − [the] (b = 0);
- v_R = [here] + [red] + [saw] + [see] + [think] + [there] − [that] (b = 1): predicate counter;
- v_I = [I] + [the] − [of] − [on] − [saw] − [see] − [think] (b = 1): noun-phrase counter, "NPs minus NP-embedding heads".
Rule-by-rule check for v_I: NP → the N (+1); PP → P NP (−1 + 1 = 0, so NP PP keeps +1); RC → that Agr Pred (0); RC → that NP saw (+1 − 1 = 0); VP → Pred (0) | see NP (−1 + 1) | think that S0 (−1 + S0); S0 → NP Agr VP (+1 + 0 + VP); DECL = NP Agr VP . → 1; Q → 1; OBJ = I saw NP . → 1 − 1 + 1 = 1; EXIST → 1. Similar checks for v_R and v_N.
In regimes T1 and T2, the type markers ([I], [there], [?]) give further trivial invariants (dimensions 8 and 6, `code/expA_invariants_output.txt`).

**Proposition 1.3 (the boundary is not determined by the invariant space) [PROVED].** v_I has b = 1 on every sentence type, and its first positive prefix in every DECL is at position 0 ("the"), never at the main Agr (which is at position ≥ 2). v_R gives weight 0 to every Agr token, so its first positive prefix is never at the main Agr (it falls on a predicate word after it). Hence the invariant space contains b = 1 invariants with three different boundary predictions, all consistent with every sample.

**Theorem 1.4 (L1-simplicity depends on lexicon sizes) [PROVED].** Fix end-mark weights 0 and require b_g ≥ 1 on every type.
(a) L1(w*) = |Agr| + 2 and L1(v_I) = |P| + 5, where |Agr| and |P| are the numbers of Agr and preposition words.
(b) For the base lexicon (|Agr| = 3, |P| = 2, 4 nouns, 2 Preds), w* is the unique L1-minimiser among all integer invariants.
(c) If |Agr| + 2 > |P| + 5, w* is not an L1-minimiser.
*Proof.* (a) Count supports. (b) Write w = αw* + βv_N + γv_R + δv_I. Then b = α + γ + δ and
 L1 = |α+γ| + 3|α| + |α+γ−δ| + 4|β| + |δ−β| + 3|γ| + 2|γ−δ| + 3|δ|.
If α = 0, then γ + δ ≥ 1. With γ ≥ 1, L1 ≥ 4|γ| + 3(|γ−δ| + |δ|) ≥ 7. With γ ≤ 0, δ ≥ 1 − γ ≥ 1, so L1 ≥ 3|γ−δ| + 3|δ| ≥ 6, plus 4|β| + |δ−β| ≥ 1. Either way L1 ≥ 7.
If |α| ≥ 2, then 3|α| ≥ 6.
If α = −1, then γ + δ ≥ 2 and L1 ≥ 3 + 3(|γ| + |δ|) ≥ 9.
If α = 1, then L1 − 5 = (|1+γ| − 1) + (|1+γ−δ| − 1) + 4|β| + |δ−β| + 3|γ| + 2|γ−δ| + 3|δ|; using |1+x| − 1 ≥ −|x|, L1 − 5 ≥ 2|γ| + |γ−δ| + 4|β| + |δ−β| + 3|δ| ≥ 0, with equality iff β = γ = δ = 0. So w* is the unique minimiser, with L1 = 5.
(c) v_I is a candidate with smaller L1. ∎
**計算での確認**：Agr を 11 語にすると、L1 最小は v_R または v_I になり、境界の正答率は 0（`code/expA2_selection_output.txt`）。名詞や述語を増やしても w* のまま（L1 に効かないため）。

**Corollary 1.5 (natural lexica).** 英語の定形動詞（Agr の役をする語）の種類は前置詞の種類よりはるかに多い。語ごとの重みの L1 最小という単純さの偏りは、自然な語彙では節の数え上げを選ばない。

## 2. 事前情報の量

| 制約 | 何を決めるか | 情報量の目安 |
|---|---|---|
| b_g ≥ 1 | 符号（w と −w のどちらか） | 1 ビット |
| 整数・最小ノルム | スケール | 符号化の選択（ビットでは測れない偏り） |
| 文末記号の重み 0 | 自明な保存則 e_end（L1 = 2 で常に最小）を除く | 1 ビット相当の制約だが、**データからは出ない**。S1–S3 はこれがないため e_end を選んだ |
| 型の手掛かり（文頭語・文末記号） | 型ごとの定数 | O0 で観測できる端の情報 |

主節の位置を参照する制約は一つも使っていない。ただし「文末記号は数えない」と「L1 最小」の組み合わせが、基本語彙で w* を選ばせた。その成功は語彙の大きさの偶然による（定理 1.4）。

## 3. 分布的な選択 S5 [EXPERIMENT ONLY, 事後に追加]

S5：候補 w ごとに、すべての訓練文を最初の正到達点で左右に切り、左側として現れる文字列と右側として現れる文字列の共通部分の大きさを最大にする。
- 基本語彙：同点 10 個。境界の正答率はすべて 1.0。しかし、これらを学習者 A* に入れると、4 個では疑問文が一つも生成されなかった（`code/expB_generalization_output.txt`、C7）。
- 語彙を大きくすると同点 13 個。境界の正答率 0.723 のものを含む。A* では 7 個が生成なし。

S5 は L1 よりも語彙の大きさに強いが、一意ではない。**I1 の矢印「不変量の空間 → 境界を決める不変量」は、今回のどの原理でも閉じなかった。**

## 4. 未知語と Gold 型の障壁

- 未知語の重みは、その語を含む文と、それと一語だけ異なる既知の文の組（補題 1.1）がない限り決まらない。品詞を与えるのは O1 以上の比較条件。
- 任意の CFL や計算可能な言語の正例から有限同定することは主張しない（Gold 1967 の障壁 [KNOWN]）。ここでの結果は、固定した文法族 𝔄⁺ とその語彙についての、不変量空間の性質である。
