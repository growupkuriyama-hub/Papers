# 01 Round 4 の再監査と訂正

過去のファイルは書き換えず、ここに訂正を記す。数値は `code/r4_regression.py`（出力 `code/r4_regression_output.txt`）。

## 1. 定理 U2 は撤回し、修正する [COUNTEREXAMPLE → 修正定理は PROVED IN THIS RUN]

**PFM の定義の確認**：Round 4 の BIC は**観測のあるセルだけ**にパラメタを数える（`06` §1 の定義、`code/pfm_experiment.py` の `t1_cost` でセルごとに `k += 2`）。

**反例**（依頼書 §2.1）：単純主語の平叙文 98 件（is 49、are 49）、疑問文 2 件 "is the key here ?"（fn = ln = s）と "are the keys of the cup here ?"（fn = p, ln = s）。すべて is/are。
- fn の読み出し：Q のセルは (Q, s) = {is}、(Q, p) = {are} の二つで、どちらも純粋。
- ln の読み出し：Q のセルは (Q, s) = {is, are} の一つで、混合。
- 各セルの自由度 1、構造費用は等しい。L(ln) − L(fn) = 2 ln 2 − ½ ln 100 = **−0.916 < 0**。ln が選ばれる。
- Round 4 の U2 の付随条件（Q で ln の値 s をもつ単純主語の is が 1 件ある）は満たされている。U2 の証明の「両方の読み出しのセル集合は各群で {s, p}」が誤りだった。**U2 は撤回する**。

**修正定理 U2′.** Let S¹ be as in Round 4. For each Agr-revealing group g let V_fn(g) and V_ln(g) be the sets of values of fn and ln observed in g. Then, with observed-cell BIC,
 L(ln) − L(fn) = Σ_c n_c H(p̂_c) + ((d_ln − d_fn)/2) ln n + (c_ln − c_fn),
where the sum is over the cells of ln (all cells of fn are pure by the grammar), d_χ = number of observed cells of χ (each with one free parameter for is/are), n = |S¹|, c_χ = structural cost.
**(a) Anchored case.** If V_fn(g) = V_ln(g) for every g (for instance, both numbers occur with simple subjects in every group that contains a mismatched subject), then d_ln = d_fn, c_ln = c_fn, and L(ln) − L(fn) = Σ_c n_c H(p̂_c) ≥ Σ_c t_c ln(n_c/t_c) > 0 as soon as some cell of ln contains both forms.
**(b) General case.** fn is preferred iff Σ_c n_c H(p̂_c) > ((d_fn − d_ln)/2) ln n + (c_fn − c_ln).
**(c) Fixed-cell version.** If parameters are counted for every (group, value) cell whether observed or not, d_ln = d_fn always and (a) holds without the anchoring condition (反例のデータでは L(ln) − L(fn) = 2 ln 2 > 0）。
*Proof.* As in Round 4 U2 for the likelihood term; the penalty term is the difference of the observed-cell counts. ∎

**全ての未観測主語への予測**：D_A の予測を「すべての不一致主語」に広げるには、さらに (i) DECL で fn の両方の値のセルが観測済み（単純主語の is と are が平叙文にある）、(ii) 新しい名詞の数 λ が単純主語から既知、が必要。(ii) がないと、その名詞を含む充填部の fn は未定義。

**U3（上書き）の訂正**：型 T の不一致例が一つあっても、その例が入る ln 側のセルに**競合する形の観測**（同じ値で逆の形）がなければセルは純粋のままで、上書きは反証されない。正しくは「T 型の不一致例と、同じ群で同じ ln 値をもつ逆の形の観測が両方ある」こと。
**U4**：DECL の項だけで決まる同点なので影響なし。
**定理 S（Round 4 `07`）**：U2 を U2′(a) に置き換え、(E-agr) に「各群で両方の数の値が観測されている」を加える。

## 2. 最後の名詞（ln）と最も近い名詞（nearest）は違う [PROVED IN THIS RUN]

ln(u) は充填部（主語）の最後の名詞を読む。**動詞に表層的に最も近い名詞**（nearest）という文単位の線形規則は、平叙文では ln、疑問文・存在文では fn と同じ答えを出す（動詞が主語より前にあるから）。

**命題 2.1.** Let NEAREST be the sentence-level rule "the Agr agrees with the noun closest to it in the string". On every sentence of 𝔄 outside D_A, NEAREST and HEAD give the same form. Hence no amount of non-diagnostic data (simple subjects, Q, EXIST, OBJ) distinguishes them; only D_A does.
*Proof.* Outside D_A, a DECL subject has fn = ln, so the noun closest to the post-subject Agr is the last noun of the subject, which has the head's number. In Q and EXIST, the Agr precedes the subject, and the closest noun is the first noun of the subject, i.e. the head. ∎

**帰結**：Round 4 の「一様性による移送」が除外したのは、**充填部の読み出しとして定義した ln**（すべての枠で最後の名詞）だけである。文単位の NEAREST は除外していない。NEAREST を充填部の読み出しで書くと「平叙文では ln、疑問文では fn」という枠依存の読み出しになり、B_U（読み出しの枠間共有）がそれを定義で禁じていた。これは**一致の制御子が主語という構成素であるという構造的な仮定**を、仮説の表し方に入れていたことになる。**U2 は「階層性の創発」ではない。**

**競合の比較（同じ観測で）** — HEAD・FIRST・LAST・NEAREST・SEMANTIC は `code/agreement_rivals.py` で各列の例文に適用して確認（出力 `agreement_rivals_output.txt`）。WINDOW と枠依存の切替は解析による。実データの集計は Round 4 の判定標本：

| 規則 | 平叙文の単純主語 | 主要部の前の名詞（複合語・所有格：Golf balls are） | 疑問文・存在文の不一致 | 平叙文の後置不一致（直接証拠） | 量化主語（a lot of tiles were） |
|---|---|---|---|---|---|
| HEAD（主要部） | ○ | ○ | ○ | ○ | ×（意味的な数と一致） |
| FIRST（文の最初の名詞） | ○ | × | ○ | ○ | × |
| LAST（主語の最後の名詞、全枠） | ○ | ○ | × | × | ○ |
| NEAREST（動詞に最も近い名詞） | ○ | ○ | ○ | × | ○ |
| WINDOW-k（動詞の左 k 語以内の名詞） | ○ | ○ | 規則の定義による | ×（k が小さいとき） | ○ |
| 枠依存の切替（DECL は ln、Q は fn） | ○ | ○ | ○ | × | ○ |
| SEMANTIC（主語の意味上の数：量化詞なら補部） | ○ | ○ | ○ | ○ | ○ |

**実データでの判定（大人の発話 549,010 件）**：平叙文の後置不一致の直接証拠は約 77 件（判定標本 21/21 が主要部と一致）。量化主語は判定標本で 9 件、すべて補部の名詞と一致。主要部の前の名詞（自動抽出 222 件中 214 件が主要部と一致）は FIRST を否定する。**NEAREST と枠依存の切替を否定するのは直接証拠だけ**で、英語の子ども向け発話にはそれがある。量化主語は HEAD に対して、NEAREST・SEMANTIC に有利な証拠である。

## 3. 定理 R の正確な閾値 [PROVED IN THIS RUN]

正確な判定は **Γ = n₁ KL(p̂₁‖p̂) + n₂ KL(p̂₂‖p̂) と符号費用差 Δκ の比較**。Γ > Δκ なら分割、Γ < Δκ なら合併、Γ = Δκ は同点（同点の処理は事前に決める。今回は合併を選ぶ）。

対象セルの観測が 0（k = 0）のとき、支持集合での KL の分解から
 Γ ≥ n₁ KL(p̂₁‖p̂) = −n₁ ln(1 − p̂(g*)) + n₁ KL(p̂₁ ‖ p̂(·|G∖{g*})) ≥ −n₁ ln(1 − p̂(g*)) ≥ n₁ p̂(g*) = λ
（p̂(g*) = 1 のときは p̂₁ がその支持をもたず Γ = ∞ という境界の場合）。したがって **λ > Δκ は分割の十分条件だが必要条件ではない**。λ が小さくても、他の枠での分布の違いで Γ は大きくなりうる（`r4_regression_output.txt`：λ = 0.48 で Γ = 174）。k > 0 のときは λ だけでは決まらない。Round 4 の「λ が Δκ を超えるときだけ」は誤りで、「Γ が Δκ を超えるとき、かつそのときに限る」と訂正する。

**BIC 以外の符号との対照**（二枠の複雑主語部分だけの計算で、PFM 全体の費用ではない）：

| データ | Beta(1,1) 周辺尤度 | Beta(½,½) 周辺尤度 | NML |
|---|---:|---:|---:|
| 実測（Aux あり 1/67、Aux なし 28/536） | log BF(分割/合併) = −1.94 | −1.12 | −1.15 |
| 仮に Aux ありの疑問 0/66 | −0.76 | +0.72 | +1.01 |

いずれも特徴の構造費用（ln 5 ≈ 1.6）を含まない。実測では三つの符号すべてが合併（H）を支持する。仮に決定的な例が 0 件でも、構造費用を加えれば合併が残る（+1.01 − 1.61 < 0）。BIC は境界パラメタ（確率 0）や潜在クラスの特異性で近似が悪くなりうる。上の周辺尤度と NML は二項モデルの正確な値。

## 4. Round 4 の評価の訂正

U2 の撤回と、一様性が除外したのが「充填部の最後の名詞」だけで NEAREST ではないことを反映し、Round 4 の (i) 証明済みのみの評価を 60 → **55** に下げる（根本問題 18 → 15、数学 8 → 6）。
