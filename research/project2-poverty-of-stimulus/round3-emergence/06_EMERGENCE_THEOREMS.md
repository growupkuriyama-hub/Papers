# 06 創発の定理：位置指定の二分法（主結果）

## 0. 結論

- 単純主語の疑問文だけでは、どんな位置指定言語でも最短規則は `FIRST`（線形規則 L）か `LAST` になる。
- **前置副詞節つきの疑問文**（"If it's hot, won't it burn you?"）が `FIRST` を、**補文述語の疑問文**（"Do you think he was climbing into bed?"）が `LAST` を否定する。どちらも**複雑主語を含まない非診断データ**で、子ども向け発話にそれぞれ約 150 件・約 6,800 件ある（`03`）。複雑主語の決定的な極性疑問文は 2 件だった。
- この二種の証拠があるとき、最短の整合規則は**位置指定の原始操作**で決まる。
  - **支配**（「S の娘の Aux」）が原始的な言語では、`DAUGHTER Aux` = 主節規則 H が唯一の最短規則。全深さ・未知語彙で正しい。
  - **線形順序**（「範疇 c を飛ばしてから最初の Aux」）しかない言語では、`AFTER Adv FIRST`（副詞節は構造的に飛ばすが、主語の中は線形）が唯一の最短規則で、**複雑主語のすべてで線形型の誤り**を予測する。
- どちらの場合も H と最良の逸脱の差は定数（一様符号で 1 トークン）であり、定理 M の上界と整合する。

したがって構造依存性は二層に分かれる。
- **構造感受性**（何らかの構成素を参照すること）は、頻繁な非診断データによって**強制**される。
- **一様な支配による参照**（主語の内部にも同じ構造関係を使うこと）は、**支配を原始とする表現**という事前の選択によって決まる。

## 1. 定義（English）

World 𝔉⁺ (`08` §0.1): S → (Adv)? NP Aux VP, Adv → (if | when) S₀ ",", S₀ → NP Aux VP; NP, RC, VP as in 𝔉 (subject/object relatives with centre embedding, clausal complements Vc that S₀); Aux ∈ {can, will}. Every S has exactly one Aux daughter; τ_H(x) = the position of that Aux.

Locate-rule programs over the learner's parse of x (root children k₁ … k_m):
`FIRST` / `LAST` = leftmost / rightmost Aux token in the remaining span; `AFTER c r` = if the first remaining root child has category c, drop it, then run r; `DAUGHTER l` = the remaining root child of category l (defined only if l = Aux); `IF CX r₁ r₂` = r₁ if the subject NP contains an Aux, else r₂. Categories c ∈ {Adv, NP, RC}, labels l ∈ {Aux, NP, VP, Adv}.
DSL_dom = all constructors; DSL_seq = all but `DAUGHTER`. Cost = number of tokens (uniform code, fixed in advance).

Training conditions (no question with a complex main subject):
(a) some simple-subject question with a fronted adverbial whose clause contains an Aux;
(b) some simple-subject question whose predicate is a clausal complement containing an Aux;
(c) [optional] one item of complex-main-subject operator evidence (a diagnostic question, or a complex-subject tag under a locate rule shared by Q and TAG).
A program is T-consistent if it selects the fronted (resp. tag-copied) Aux on every training item.

## 2. 定理 D [PROVED IN THIS RUN]

**Theorem D (addressing dichotomy).** Let T contain items of types (a) and (b) and otherwise only simple-subject questions.
(D1) In DSL_dom, `DAUGHTER Aux` (2 tokens) is the unique minimum-cost T-consistent program, and ⟦DAUGHTER Aux⟧ = τ_H on all of 𝔉⁺ (every depth, every lexical item, with or without adverbials). The cheapest T-consistent program that deviates from τ_H somewhere has exactly 3 tokens (`AFTER Adv FIRST`).
(D2) In DSL_seq, `AFTER Adv FIRST` (3 tokens) is the unique minimum-cost T-consistent program; on every sentence whose main subject contains an Aux it selects the leftmost Aux inside the subject. The cheapest program computing τ_H on all of 𝔉⁺ has 5 tokens (`AFTER Adv AFTER NP FIRST`).
(D3) If T also contains an item of type (c) (with a simple predicate and no adverbial), then in DSL_dom the minimum is still `DAUGHTER Aux` and the cheapest consistent deviator has ≥ 4 tokens; in DSL_seq no program with ≤ 4 tokens is T-consistent, and the 5-token minimizers include `AFTER Adv AFTER NP FIRST` (= τ_H) and `AFTER NP AFTER Adv FIRST`, which errs exactly on sentences with both a fronted adverbial and a complex subject.
(D4) Without (a), `FIRST` (1 token) is T-consistent in both languages; without (b), `LAST` (1 token) is. Hence neither condition can be dropped from (D1).

*Proof.* Programs of ≤ 2 tokens are `FIRST`, `LAST` and (in DSL_dom) `DAUGHTER l`. On an (a)-item `FIRST` selects the Aux inside the adverbial clause, which precedes the main Aux. On a (b)-item `LAST` selects the Aux inside the complement, which follows it. `DAUGHTER l` with l ≠ Aux selects no Aux. `DAUGHTER Aux` selects the unique Aux daughter of S, which is the main Aux by the grammar, on every sentence of 𝔉⁺. `AFTER` needs ≥ 3 tokens and `IF` needs ≥ 4. This proves the first part of (D1).
Three-token programs are `AFTER c r` with r ∈ {FIRST, LAST}. `AFTER Adv FIRST`: after dropping a fronted adverbial (if any), the remaining span starts with the main subject; if the subject is simple it contains no Aux, so `FIRST` returns the main Aux. Hence it is consistent with every simple-subject item. If the subject contains an Aux, that Aux precedes the main Aux and is returned. `AFTER Adv LAST`, `AFTER NP LAST` and `AFTER RC LAST` fail on a (b)-item (the complement's Aux is last). `AFTER NP FIRST` fails on an (a)-item, since the first root child is Adv, nothing is dropped, and `FIRST` returns the adverbial's Aux. `AFTER RC FIRST` equals `FIRST`, because no root child is an RC. This gives (D2)'s first part and the 3-token deviator in (D1).
In DSL_seq, the 4-token programs are `IF CX r₁ r₂` with r_i ∈ {FIRST, LAST}. None computes τ_H: simple subjects with complements make `LAST` wrong, and simple subjects with adverbials make `FIRST` wrong. `AFTER Adv AFTER NP FIRST` drops the adverbial and then the subject, so `FIRST` returns the main Aux. This proves (D2).
For (D3), a (c)-item refutes `AFTER Adv FIRST`. Both 4-token `IF` programs fail on an (a)- or (b)-item: `IF CX LAST FIRST` returns `FIRST` on the simple-subject (a)-item, and `IF CX FIRST LAST` returns `LAST` on the (b)-item. `AFTER NP AFTER Adv FIRST` passes every training item. It drops the subject when it comes first, or else the adverbial; then `FIRST` returns the main Aux whenever the remaining subject is simple. With an adverbial and a complex subject, it drops only the adverbial and returns an Aux inside the subject. (D4) is immediate. ∎

計算機確認（`code/exp_dsl.py`、7 トークン以下の全プログラム：DSL_dom 364 個、DSL_seq 136 個）：上記のすべてが成り立ち、さらに C3・C7 では DSL_dom の最良の逸脱が 5 トークン（差 3）であることを確認。テスト 150 文（深さ 2、中央埋め込み、未知名詞 dog、前置副詞節＋複雑主語）で、`DAUGHTER Aux` は 150/150 H、`AFTER Adv FIRST` は 0/150 H（150 件すべて主語内の助動詞を選ぶ）。

## 3. 共有による反証の移送 [PROVED IN THIS RUN]

**Proposition S (transfer of refutations).** Let constructions c = 1..k (questions, tags, …) use locate rules. With a **shared** rule, the conclusion of (D1) holds as soon as the union of the k training sets contains an (a)-item and a (b)-item. With **independent** rules, it holds for construction c only if c's own training set contains both. Under i.i.d. sampling with per-utterance rates α_c, β_c of (a)- and (b)-items in construction c, the expected waiting time is at most 1/Σ_c α_c + 1/Σ_c β_c for the shared learner, while the independent learner needs every c to see both. For c this takes at least max(1/α_c, 1/β_c) in expectation, which is unbounded as α_c → 0.
*Proof.* Consistency for a shared rule is consistency with the union of the training sets, and the proof of (D1) uses only the existence of the two items. The waiting-time bounds are those of geometric variables: the first (a)-item in the union arrives at rate Σ_c α_c. ∎

これが今回の「構文横断的移送」の正確な形である。移送されるのは診断の答えではなく、**競合規則を否定する証拠**である。付加疑問・否定・省略など同じ位置指定を共有する構文の前置副詞節・補文の例が、疑問文の規則選択に効く。

## 4. 定理 D が言っていること・いないこと

- 言っていること：一般的な圧縮原理（一様符号の MDL）は、表現が支配を原始とする限り、複雑主語の直接例なしに H を選ぶ。そのために必要なデータは非診断的で、実際の子ども向け発話に十分ある（`03`）。
- 言っていないこと：支配による指定が原始的であることそのものは、データから導かれていない（D2 が反例）。差は定数で、符号の閾値を越えれば反転する（O2）。DSL は小さく、自然言語の規則言語のすべてを代表しない。学習者が文法 G（S の娘構造）を正しく得ていることを前提にしている（その部分は Round 2 の範疇の問題）。

## 5. 失敗したルート [FAILED ROUTE]

**「定理 F」（局所窓の規則は訓練データだけで否定される）**：当初、幅 w の局所窓で Aux を選ぶ規則（Round 2 命題 W の族）は、(a)・(b) の非診断データだけで否定できると予想した。誤り：w ≥ 3 では「(文頭|,) the N *」のような窓が単純主語の訓練データすべてと整合する（前置副詞節の後ろのコンマも窓に入る）。局所窓を否定するのは複雑主語の例（Round 2 命題 W）であり、非診断データではない。この予想は取り下げた。O4 の正則関数一般の問題は未解決のまま。
