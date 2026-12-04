# 04 補題 I0：既知の重みによる境界の回復と、その限界

## 1. 設定（English）

Grammar 𝔄⁺ (`11` §0.1). Weight w* : Σ → ℤ, w*(that) = −1, w*(a) = +1 for a ∈ Agr = {is, are, can}, w*(saw) = +1, w*(x) = 0 otherwise. Extend additively to strings; for x = x₁…x_k write π_i(x) = w*(x₁…x_i) (prefix sums), π_0 = 0.

Note on the alphabet: `saw` is both the closing verb of an object relative (that NP saw) and the main verb of OBJ (I saw NP .). `that` is both the relativiser and the complementiser (think that S0). Both double roles are kept.

## 2. 補題 [PROVED IN THIS RUN]

**Lemma I0.1 (mutual induction).** For every derivation:
(a) u ∈ L(NP) ∪ L(PP) ∪ L(RC) ∪ L(VP) ⟹ w*(u) = 0 and π_i(u) ≤ 0 for all i;
(b) s ∈ L(S0) ⟹ w*(s) = 1, π_i(s) ≤ 0 for every i before the position of the main Agr of s, and π_i(s) ≤ 1 for all i.
*Proof.* Induction on derivation height.
- NP → the N: weights 0, 0.
- NP → NP PP, PP → P NP: concatenations of strings with sum 0 and nonpositive prefixes (P has weight 0); such concatenations keep both properties.
- RC → that Agr Pred: prefix sums −1, 0, 0.
- RC → that NP saw: −1, then −1 + (prefixes of NP, ≤ 0) ≤ −1, then −1 + 0 + 1 = 0.
- NP → NP RC: concatenation as above.
- VP → Pred: 0. VP → see NP: 0 then NP. VP → think that S0: 0, −1, then −1 + (prefixes of S0, ≤ 1) ≤ 0, total −1 + 1 = 0.
- S0 → NP Agr VP: prefixes of NP ≤ 0 (before the main Agr), then 0 + 1 = 1 at the Agr, then 1 + (prefixes of VP, ≤ 0) ≤ 1, total 1. ∎

**Corollary I0.2 (first positive prefix).** For DECL x = u a v . the first index i with π_i(x) > 0 is the position of the main Agr a; for Q x = a u v ? it is 0 (the fronted Agr); for OBJ x = I saw u . it is 1 (saw); for EXIST x = there a u . it is 1 (a). In all four sentence types the total is w*(x) = 1.
*Proof.* Lemma I0.1(a) for u, then the +1 of a (or saw). ∎

## 3. 拡張で何が壊れるか [PROVED（各項目は具体例で確認）]

| 拡張 | 結果 |
|---|---|
| 前置副詞節 if S0 , DECL（w(if) = −1、w(,) = 0 とする） | 保たれる：if S0 , は和 0、接頭辞 ≤ 0（S0 の和 1 と if の −1）。最初の正到達点は主節の Agr。Round 3 の FIRST が誤った場所で正しい |
| 名詞句の等位 NP and NP（w(and) = 0） | 保たれる |
| 文の等位 S and S | 全体の和が 2。最初の正到達点は第一の等位節の Agr（定義としては正しいが、型ごとの定数が変わる） |
| **ゼロ関係詞**（the toys you got are …） | **壊れる**：開き手（that）がないので関係節の定形動詞 got で和が正になる。英語の子ども向け発話で頻繁（Round 4 の判定例 "The packet they all came in is orange"） |
| 主動詞だけの文（do-support なし：the boy swims .） | 定形の主動詞に +1 を与えれば保たれる。ただし同じ語形が定形・非定形を兼ねる（swim）と、語ごとの重みでは決まらない |
| that の指示詞用法（that boy）・代名詞用法（that is red） | 語ごとの重みでは that に −1 を一意に与えられない。実データでは語形ごとの多数決で that の重みが 0 になった（`10`） |

## 4. 必須の障壁：境界の検出と範疇の同定は別 [PROVED IN THIS RUN]

D: the boy that is red can swim .　H: can the boy that is red swim ?　L: is the boy that red can swim ?

**Proposition I0.3 (H/L are not separated by additive information).**
(a) H and L have the same Parikh vector at the class level (Agr merged); at the word level they differ only by which Agr token is fronted.
(b) Let u be any string with w(u) = 0 and π_i(u) ≤ 0 for all i, for an additive weight w with w(a) ≥ 0 for the Agr tokens. If u contains an Agr token a₁, then u′ = (u with that occurrence of a₁ deleted) · a, for any Agr token a with w(a) = w(a₁), also satisfies w(u′) = 0 and π_i(u′) ≤ 0.
(c) Consequently, the H filler "the boy that is red" and the L filler "the boy that red can" both satisfy "sum 0, all prefix sums ≤ 0" under w*; more generally no condition on (Parikh vector, prefix-sum bounds) separates the class of H fillers from the class of L fillers.
*Proof.* (a) Fronting moves one token. (b) Deleting a₁ lowers every later prefix sum by w(a₁) ≥ 0, so they stay ≤ 0; the total becomes −w(a₁); appending a restores it to 0, and the prefix before the appended token is −w(a₁) ≤ 0. (c) Apply (b) to the subject u of any D with a subject relative. ∎

**一般化**：可換モノイドへの準同型（Parikh 写像を経由する任意の不変量）は、クラス水準で H と L の充填部に同じ値を与える。区別には**順序の情報**が必要。今回の最小の追加は二つのどちらかで十分だった（`06` 定理 Q）。
- **端の制約**：充填部の終了語の集合に Agr が入らない。
- **2-局所制約**：bigram (that, Pred) が観測されない。

これらは非可換な有限モノイド（2-局所テスト）であり、加法的な重みとは別の情報である。

## 5. 位置づけ

補題 I0.1 は、開き手と閉じ手が語として見えている（that が開き、Agr と saw が閉じる）one-counter 型の境界検出で、Level 0（正しい重みを与えれば境界がわかる）にあたる。Chomsky–Schützenberger の定理（文脈自由言語は Dyck 言語と正則言語の交わりの準同型像）と同じ形の構造で、[KNOWN] の範囲の事実を 𝔄⁺ に当てはめたもの。重要なのは重みが観測から得られるかどうかで、それが `05` の主題である。
