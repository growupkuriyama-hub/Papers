# 06 B1：構文木を与えない学習での潜在インターフェースと現象間の移送

## 0. 要約

構文木・品詞・主語位置・変換対を与えず、**文字列（O0）**だけを観測する確率的な枠クラス学習者（PFM）を定義した。この学習者は、文の端に固定された文脈（枠）の間の文字列（充填部）に、読み出し関数 χ で値を与える。そのうえで、枠の種類ごとに「どの一致形が来るか」と「どの枠に現れるか」を多項分布で表す。

主結果は次の三つ。
1. **定理 U（一様性による移送）**：一致の読み出し χ¹ を枠のあいだで共有する（一様性）と、**疑問文・存在文**の非診断データが平叙文の一致を決める。共有しない（分割）学習者では、平叙文の一致は平叙文の不一致例がない限り決まらない。
2. **定理 A（前置）**：枠分布の読み出し χ² で、助動詞を含む複雑主語が他の複雑主語と同じ値を取るなら、主語が助動詞を含む疑問文は H の形で生成される。この合併が選ばれるかどうかは**定理 R**（`08`）で決まる。
3. 二つの現象では非診断の向きが逆になる。前置では平叙文と目的語位置が非診断で、疑問文が診断である。一致では疑問文と存在文が非診断で、平叙文が診断である。同じ一様性バイアスが両方を扱う。

条件付きの部分：L 型の疑問文を除外するには、**充填部のクラス X**（名詞句の文字列集合）が同定されていることが要る（仮定 X）。これは Round 2 の定理 A が 𝔉 の NP について示した種類の結果で、𝔄（前置詞句を含む）については未証明。

## 1. 定義（English）

**World 𝔄** (`10` §0.1). Σ is the disjoint union of {the}, N_s, N_p, P, {that}, {is}, {are}, {can}, Pred, {saw}, {I, there, ., ?}.
NP_n → the N_n | NP_n PP | NP_n RC_n;  PP → P NP_m;  RC_n → that Agr_n Pred | that NP_m saw;  Agr_s = {is, can}, Agr_p = {are, can}.
Sentences: DECL = NP_n Agr_n Pred . ; Q = Agr_n NP_n Pred ? ; OBJ = I saw NP_m . ; EXIST = there Agr_n NP_n . (Agr ∈ {is, are} in EXIST).
For u ∈ L(NP): fn(u) = number of the first noun of u; ln(u) = number of the last noun of u.

**Lemma 1 (head = first noun) [PROVED].** For every u ∈ L(NP_n), fn(u) = n.
*Proof.* Induction on derivations: the N_n has first noun N_n; NP_n PP and NP_n RC_n begin with a string of L(NP_n). ∎

**Lemma 2 (edge segmentation is O0-computable and unique) [PROVED].** Let Φ = {DECL_{a,p} = (ε, a p .), Q_{a,p} = (a, p ?), OBJ = (I saw, .), EXIST_a = (there a, .)}. Every sentence s of 𝔄 has exactly one decomposition s = l u r with (l, r) ∈ Φ, and u is the subject (object) NP.
*Proof.* The group is determined by the first token and final punctuation (I → OBJ; there → EXIST; an Agr token with final ? → Q; the with final . → DECL); within a group, l and r have fixed lengths (0/1/2 and 3/2/1), so u is determined. ∎
*Remark.* This uses only the observable edges. It does not give constituent structure inside u, nor the subject boundary in sentences whose predicate has unbounded length (the general case is open; `14`).

**Observation.** Each training sentence yields a triple (g, a, u): group g ∈ G = {DECL, Q, OBJ, EXIST}, agreement form a (None for OBJ), filler u.

**Readout library.** F is a finite set of functions Σ* → finite sets; in this run F = {fn, ln, cx, ax, th} with cx(u) = [|u| > 2], ax(u) = [u contains is/are/can], th(u) = [u contains that]. For χ ⊆ F, χ(u) is the tuple of values. Noun number is not given: λ(w) for a noun w is learned from simple fillers "the w" by which of is/are co-occurs with it (O0; Lemma 2 makes this a count over observed triples).

**PFM.** A model is M = (χ¹_g (g ∈ {DECL, Q, EXIST}), χ², θ¹, θ²) with
P(g, a | u) = θ²_{χ²(u)}(g) · θ¹_{g, χ¹_g(u)}(a).
- *Frame-uniform* (bias B_U): χ¹_DECL = χ¹_Q = χ¹_EXIST (one agreement readout for all frames).
- *Split*: the χ¹_g are chosen independently.
(The filler marginal π(u) is common to all models and cancels; generation outside the learned filler class X is excluded by π, see Assumption X.)

**Code length (BIC-MDL).** L(M; S) = −ln P̂(S) + Σ_cells (d_cell/2) ln n + c(M), where P̂ uses maximum-likelihood parameters, a cell is a (value) for θ² or a (group, value) for θ¹ with ≥ 1 observation, d_cell = (number of outcomes − 1), and c(M) = ln|F| × (number of selected features, counted once per distinct readout). For the agreement task only observations with a number-distinctive form (is/are) are used (the modal can carries no number; Assumption D).

**Predictions.** For a diagnostic triple (g*, u): agreement = argmax_a θ¹_{g*, χ¹(u)}(a) if the cell has data, otherwise *undetermined*; frame admissibility = [θ²_{χ²(u)}(g*) > 0] if the value has data, otherwise undetermined.

**Assumption X (filler class) [CONDITIONAL].** The learner's filler marginal π has support exactly L(NP) (e.g. obtained by a distributional class-identification result of the Round 2 Theorem A type for 𝔄).

## 2. 定理 U：一様性による一致の移送 [PROVED IN THIS RUN]

Let S be a finite sample of observations from L(𝔄) \ D_A, where D_A = DECL sentences whose subject u has fn(u) ≠ ln(u) and form a ∈ {is, are}. Let S¹ be its distinctive-form observations in DECL, Q, EXIST. Consider agreement readouts χ¹ ∈ {{fn}, {ln}} (and refinements below).

**(U1) Non-identifiability without cross-frame evidence.** If every (g, a, u) ∈ S¹ has fn(u) = ln(u), then for every group g the cells of {fn} and {ln} contain identical observations, so the uniform models with χ¹ = {fn} and χ¹ = {ln} have equal code length, and they predict opposite forms on every u ∈ D_A.
*Proof.* On S¹ the two readouts coincide observation by observation, so the partitions into cells, the ML parameters, the likelihoods and the parameter counts coincide; the structural costs are equal (one feature each). On u ∈ D_A, the cell (DECL, fn(u)) contains simple subjects with form Agr_{fn(u)} only, and the cell (DECL, ln(u)) contains only Agr_{ln(u)}, by the grammar. ∎

**(U2) Transfer under frame-uniformity.** Suppose S¹ contains t ≥ 1 observations (g, a, u) with g ∈ {Q, EXIST} and fn(u) ≠ ln(u), and, for each such g and each number value v occurring as ln(u) among them, at least one observation (g, Agr_v, u′) with fn(u′) = ln(u′) = v. Then
 L({ln}; S) − L({fn}; S) ≥ Σ_c t_c ln(n_c / t_c) > 0,
where c ranges over the cells (g, v) of {ln} that receive mismatched observations, t_c is their number and n_c the cell size. Consequently, the frame-uniform MDL learner restricted to these two readouts selects {fn}, and predicts the head form on every u ∈ D_A.
*Proof.* By the grammar every distinctive form agrees with fn (Lemma 1 and the rules), so every cell of {fn} is pure and its empirical entropy is 0. In the cell c = (g, v) of {ln}, the t_c mismatched observations carry Agr_{¬v} and the others carry Agr_v; its negative log-likelihood at the ML estimate is n_c · h(t_c/n_c) ≥ t_c ln(n_c/t_c) (binary entropy bound h(x) ≥ x ln(1/x)), and it is > 0 because both outcomes occur. The cell sets of the two readouts have the same values {s, p} per group, so the parameter and structural costs are equal. Since χ¹ is shared, the DECL prediction uses fn: the cell (DECL, fn(u)) contains simple subjects with form Agr_{fn(u)}. ∎

**(U3) Readout refinements and overrides (cheap override for agreement).** Let χ¹ = {fn} ∪ E for features E (e.g. {ln}, or an override "use ln when th(u)"). On S¹ every refinement of {fn} still has pure cells, so its likelihood equals that of {fn} and its code length is larger by its extra parameters and structural cost. An override that uses ln on a filler type T is refuted (its cells become impure, as in U2) iff S¹ contains a mismatched Q/EXIST observation of type T; otherwise it costs only its extra structural and parameter terms, a constant independent of |S| except for the ½ ln n per extra cell.
*Proof.* As in U2, cell by cell. ∎
This is the Round 3 Theorem M at the level of filler types. The override is not refuted by "diagnostic absence"; it is refuted by **attested mismatched fillers of the same type in a non-diagnostic frame**.

**(U4) Necessity of uniformity for the transfer.** For split models, χ¹_DECL is chosen from DECL observations alone. If S¹ has no DECL observation with fn ≠ ln, then χ¹_DECL = {fn} and χ¹_DECL = {ln} tie exactly (U1 applied to DECL), whatever S contains in Q and EXIST. Hence no split learner's DECL prediction on D_A is determined by the Q/EXIST evidence.
*Proof.* The split code length is a sum of independent terms, one per group; the DECL term depends only on DECL observations. ∎

## 3. 定理 A：前置（枠の選択）[PROVED IN THIS RUN；L の除外は CONDITIONAL]

Let D_Q = Q sentences whose subject u satisfies ax(u) (a subject relative containing Agr). Consider frame readouts χ² ∈ {{cx}, {cx, ax}} (with any further features held fixed).

**(A1)** If χ² = {cx}, S contains at least one Q observation with a complex filler (cx = 1, ax = 0), and at least one observation of an ax-filler in some frame, then θ²_{cx=1}(Q) > 0, so every u ∈ L(NP) with ax(u) is admissible in the Q frame; the generated string is a u p ? with a = Agr_{fn(u)} — the H question. Under Assumption X, the L question (first Agr fronted) is not generated, because its filler is not in L(NP).
*Proof.* Admissibility is by definition; the agreement form follows from U2 (or from simple subjects if U2's hypothesis fails, in which case the form is undetermined but the frame choice is still H). For the L question a₁ x p ?, the filler between a₁ and p is u with its first Agr deleted and the main Agr inserted after the relative clause; deleting the Agr of a subject relative "that Agr p" leaves the factor "that p" (p ∈ Pred), which no string of L(NP) contains (after "that", every NP continues with an Agr or with "the"). ∎

**(A2)** If χ² = {cx, ax} and S has no Q observation of an ax-filler, then θ²_{(1,1)}(Q) = 0: the model predicts avoidance (C) on D_Q.

**(A3) Selection.** Which of (A1) and (A2) the MDL learner chooses is given exactly by Theorem R (`08` §1): the split is chosen iff the empirical information n₁ KL(p̂₁‖p̂) + n₂ KL(p̂₂‖p̂) exceeds its extra cost.

## 4. 二つの現象の対応

| | 前置（frame choice, χ²） | 一致（agreement, χ¹） |
|---|---|---|
| 共有されるもの | 充填部の値と枠分布（複雑主語が Q 枠にも来る） | 一致の読み出し（すべての枠で同じ χ¹） |
| 非診断の証拠 | 複雑主語の平叙文・目的語（ax を含む充填部が X に属すること）、助動詞を含まない複雑主語の疑問文（複雑主語の値が Q 枠をとること） | 主語が不一致の**疑問文・存在文**（主語より前に Agr があるので「最も近い名詞」と「頭の名詞」が一致する） |
| 診断 | 主語に Agr を含む疑問文（D_Q） | 主語が不一致の平叙文（D_A） |
| 競合 | L（充填部クラスの外：仮定 X）、C（ax による分割：定理 R） | 最近接（ln：U2 で反証）、分割学習者の未決定（U4）、型ごとの上書き（U3） |
| 実データ（`09`） | 決定的な疑問 1、複雑主語の疑問（Agr なし）約 28、平叙文の Agr を含む複雑主語 約 66 | 平叙文の不一致 約 77（直接証拠）、疑問文・存在文の不一致 約 113（非診断） |

**注意（定義上の帰結ではない理由）**：一致と前置に共通なのは「同じ HEAD」ではなく、**枠をまたいで充填部に同じ値を与える**という制約である。この制約は前置では χ² に、一致では χ¹ に効き、二つの読み出しは別々に選ばれる（定理 U と A は独立に証明され、実験 C4/C5 で別々に効く）。共通部品を仮定した帰結ではなく、**同じ種類の制約が二つの独立な選択問題に効く**ことが主張である。

## 5. 失敗したルート [FAILED ROUTE]

- 一つの χ を一致と枠選択で共有する版（`10` の事前固定どおりの実験）：χ に (fn, ln) を含めると、不一致の充填部が平叙文に現れないこと自体が枠分布の情報になり、一致のセルが空になって予測が未決定になった（C1/C2 の seed 1, 2）。これは**診断の不在が間接否定証拠として働く**現象で、定理 R の一致版である。一致と枠選択の読み出しを分ける（定理 U と A）と、二つの効果は分離できる。この分離は実験を見たあとの理論の修正なので、`10` では事後の変更として記録した。
