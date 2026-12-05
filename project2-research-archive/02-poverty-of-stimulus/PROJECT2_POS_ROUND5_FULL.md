# PROJECT2 POS — Round 5: Emergence of Syntactic Structure from Distributional Invariants

統合版。各節は round5-invariants/ の同名ファイルそのもの（証明・反例・仮定・失敗・修正履歴を省略していない）。branch project2/poverty-of-stimulus-research、基点 main 04b687c40cabd6afaed7520426af65a8aa0ff37d。自己監査であり独立査読ではない。主要定理の文は英語、説明と評価は日本語。

---

<!-- file: 00_PROGRESS.md -->
# 00 PROGRESS — Round 5：分布的不変量からの統語構造の創発

## 開始時の状態（2026-12-04 20:12 JST）

| 項目 | 値 |
|---|---|
| 基点 main | `04b687c40cabd6afaed7520426af65a8aa0ff37d`（`git ls-remote` で origin/main と一致） |
| 研究ブランチ HEAD（開始時） | `a159dd774efaeb4754090e7eab29c4a325af94e4`（Round 4 末尾。origin と一致。`git merge-base --is-ancestor` で祖先を確認） |
| 作業ディレクトリ | ローカルの浅い clone `/home/claude/papers`（Round 4 で作成）。bundle からの復元は不要 |
| push 権限 | Round 4 で許可済みのセッション権限を引き続き使う。最初の commit の push で確認する |
| 保存先 | `research/project2-poverty-of-stimulus/round5-invariants/` |
| 変更しないもの | main、過去ラウンドのファイル、既存論文、他ブランチ。PR・マージ・投稿・force push はしない |
| 注意 | Round 3 で `__pycache__` の .pyc が commit されていた。今回は `PYTHONDONTWRITEBYTECODE=1` で実行し、過去ファイルを変更しない |

## 読んだ資料

依頼書 `claude_pos_round5.md`、Round 4 の `04`–`08`, `10`, `14` と `code/pfm_experiment.py`（PFM の BIC は観測済みセルだけを数える：`t1_cost` の `k += 2` はセルごと、`t2_cost` は値ごとに `len(GROUPS)-1`）。

## 最初の証明課題

1. Round 4 定理 U2 の反例（観測済みセル数の差）の数値確認と、修正定理。
2. 定理 R の閾値の言い方の訂正（λ > Δκ は十分条件で必要条件ではない）。
3. 補題 I0（既知の重みで主節 Agr の境界を回復）の帰納証明と、H/L の Parikh 同値の障壁。
4. 𝔄 の正例の差行列の厳密な零空間。重みを知らずに境界を学べるか。

## 記録（commit ごと、完全 SHA。各 commit を origin に push し、`git ls-remote` で確認）

| SHA | 内容 |
|---|---|
| 07a1b375d9340cf84eed9f4bc86c9bc07a9b2cce | 開始 |
| 64164ec3202d2a32f2fe243c222ae4645db8326f | Round 4 の訂正（U2 撤回と修正、最後の名詞と最近接の名詞、R の正確な閾値、Beta/NML） |
| 22580c980215b11deae732a387bf013af8de069c | 実験の事前固定 |
| b9a3a84b5c49873f48512350c7efc5a83f6713c1 | 実験 A・A2（探索的）・X・B |
| ef5184bc625866337a4193d0ff684923a210a868 | コーパス確認の事前固定 |
| 1c29cb7ba64277d3563a71e3abfc869322ba83d7 | コーパス結果、I0、I1 |
| 8cfa4870526319c7ffba0d644f4705dbfeebb352 | I2・I3・反モデル・計算量・監査・評価・次の命題 |
| （この commit） | 00 の更新、統合版 PROJECT2_POS_ROUND5_FULL.md |

## 結果の要約

- **Round 4 の訂正**：U2 を撤回し（観測済みセル数の反例、L(ln) − L(fn) = −0.916）、セル数を入れた U2′ に置き換えた。一様性が除外したのは「主語の最後の名詞」だけで、文単位の最近接規則は直接証拠でしか否定されない。定理 R は「Γ > Δκ ⇔ 分割」に訂正。Round 4 の (i) を 60 → 55 に訂正。
- **I0**：重み w*（that −1、Agr と saw +1）の最初の正到達点は主節の Agr（証明）。H と L の充填部は加法的な情報では区別できない（証明）。
- **I1（否定的）**：不変量空間は厳密に求まる（𝔄⁺ で 5 次元）。しかし節・名詞句・述語の三つの保存則があり、境界は決まらない。L1 最小は語彙の大きさ次第で誤る（証明）。分布的な基準 S5 も一意にならない（実験）。
- **I2**：w* を与えれば、名詞句言語は 2-局所 ∩ 釣り合いにちょうど一致する（定理 X、特徴標本 44 bigram）。H を生成し L を除外する（定理 Q）。述語言語では k ≤ 3 の局所 ∩ カウンタが失敗し、括弧の型が要る（反例）。
- **I3**：一致は直接証拠で決まり、境界の原理は効かない。主語の範囲がわかっても主要部は決まらない（複合語・量化・等位）。島：同じ深さの補文と関係節はカウンタで区別できない。
- **実データ**：節の数え上げは大人の平叙文の 78.4%（役割重み）で成立し、語形重みでは 64.4%。複雑主語の境界は 76.7%（FIRST は 66.9%）。that の重みは語形から決まらない。
- **評価**：51 / 70 / 58。判定は**方向転換**（加法的な不変量から、型つき括弧の同定へ）。
- **次の命題**：T★（型つき括弧の正例からの同定）。

## 最終確認

- 全スクリプトを再実行し、保存した出力とバイト単位で一致することを確認した。
- 保存：origin のブランチ、`project2-pos-round5.bundle`（前提 main `04b687c40cabd6afaed7520426af65a8aa0ff37d`、Round 1–5 の全履歴）、`project2-pos-round5.zip`、Project `claude/project2-pos/PROJECT2_POS_ROUND5_FULL.md`。

---

<!-- file: 01_ROUND4_CORRECTIONS.md -->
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

---

<!-- file: 02_PRIMARY_LITERATURE.md -->
# 02 一次文献（今回の調査分）

ラベル：[READ] 本文の該当部分を読んだ／[ABSTRACT ONLY] 要旨・書誌・二次資料のみ／[UNAVAILABLE] 取得不能。POS 論争の文献（Crain & Nakayama、Pullum & Scholz、Legate & Yang、Perfors ら、Berwick ら、Reali & Christiansen、Kam ら、Ambridge ら、McCoy ら、Yedetore ら）は Round 3・4 の `02` を参照。今回も本文は新たに読めていない。

| 文献 | 範囲 | 観測 | 事前構造 | 目標 | 今回との関係 |
|---|---|---|---|---|---|
| Clark & Eyraud 2007, JMLR 8（jmlr.org/papers/v8/clark07a） | [ABSTRACT ONLY] | 正例のみ | 代入可能言語 | 統語的合同の極限同定 | 要旨によれば、Harris の代入可能性を形式化して正例だけの学習アルゴリズムの基礎にし、構成素構造を学ばなくても統語的合同を学べば十分だと論じる。今回の定理 X は「構成素の境界（充填部）」を明示的に回復する点で逆の方向 |
| Clark 2010, JMLR 11:2707–2744（Contextual Binary Feature Grammars） | [ABSTRACT ONLY] | 正例＋所属質問 | 文脈の素性 | CFL の効率的学習 | 所属質問を使う。今回の O0 の結果とは混同しない |
| Kanazawa（WoLLIC 2023 招待講演、Yoshinaka との共同研究に基づく） | [ABSTRACT ONLY] | 正例＋所属質問 | 部分クラス | CFG の多項式時間同定 | 同上 |
| Neider & Löding 2010, AIB 2010-02 | [ABSTRACT ONLY] | 所属・同値質問（能動学習） | visibly one-counter 言語（入力記号の型がカウンタの操作を決める） | 多項式時間の学習 | 定理 X の名詞句言語は、that を +、Agr と saw を − とする visibly one-counter 言語と 2-局所言語の交わり。**記号の型（どの語が開き・閉じか）を与えている点が、今回の I1 の未解決部分そのもの** |
| Mathew, Penelle, Sreejith 2025, arXiv 2503.04525 | [ABSTRACT ONLY] | 所属・最小同値質問 | 決定性 one-counter オートマトン | 多項式時間の学習 | 正例のみではない |
| 栗山（TCS #1、arXiv 1409.6247 の改訂版） | 著者自身の論文（Project の R1 PDF） | 正例のみ | 固定有限モノイドの型付け | ∼h-代入可能な CFL の極限同定 | 有限モノイドの型付けは今回の 2-局所制約と同じ種類の非可換な有限情報。今回の加法的カウンタ（無限モノイド ℤ）との組み合わせは TCS #1 の枠の外 |
| García & Vidal 1990（k-testable の正例からの同定） | [KNOWN]（標準的な結果。本文は今回未確認） | 正例 | k-局所 | 極限同定 | 定理 X の 2-局所の部分の学習可能性 |
| Chomsky–Schützenberger の表現定理 | [KNOWN] | — | — | CFL = h(D_k ∩ R) | 補題 I0・定理 X は k = 1（一種類の括弧）で h が恒等写像に近い場合。述語クラスの失敗（`06` §4）は k ≥ 2 の型付き括弧が要ることを示す |
| Pearl & Sprouse 2013 | [ABSTRACT ONLY]（講義資料を含む） | 構文注釈つきの子ども向け発話 | 容器ノードの列 | 島の効果 | `07` §3：カウンタでは補文と関係節を区別できず、容器の型が要る。その型を彼らは構造として与えている |

## 新規性の判定（今回の範囲）

- 「整数モノイドで括弧の深さがわかる」ことは既知（補題 I0 は [KNOWN] の枠の具体例）。
- **既知でない可能性があるもの**（網羅的には確認していない）：
  1. 正例の Parikh 差から求めた不変量空間に複数の保存則があり、境界の重みは単純さの偏りでは語彙の大きさ次第で選ばれない、という否定的な結果（`05` 定理 1.4）。
  2. 𝔄⁺ の名詞句言語が 2-局所 ∩ visibly one-counter にちょうど一致し、その特徴標本を与えること（定理 X）。ただし形は既知の道具の組み合わせ。
  3. 述語クラスでは k-局所 ∩ カウンタが失敗し、that の型の区別が要るという反例（`06` §4）。
- 先行研究で「Parikh 不変量 → 境界 → 未経験の疑問文」を正例だけで一つの定理に結んだものは見つけていない。検索は限定的。

---

<!-- file: 03_FORMAL_MODELS_AND_INFORMATION_BUDGET.md -->
# 03 形式モデルと情報会計

## 1. 文法

𝔄⁺（`11` §0.1）。依頼書 §3 の最小文法との照合：
- 依頼書の文法は 𝔄（VP = Pred）に一致。OBJ = I saw NP . と EXIST = there Agr NP . を加えたのが Round 4 の 𝔄。今回の 𝔄⁺ は VP → see NP | think that S0 を加えた。
- saw は目的語関係節の閉じ手と OBJ 文の主動詞を兼ねる。that は関係詞と補文標識を兼ねる。どちらも隠さずに含めた。
- 数の素性：名詞と Agr（is/are）、can は中立。主語関係節の Agr は先行詞と一致する。

## 2. 観測レベル（Round 4 と同じ定義）

| レベル | 今回の使用 |
|---|---|
| O0：文字列（正例）、発話境界、文頭語・文末記号 | すべての学習（不変量空間、境界、名詞句クラス、テンプレート） |
| O1：独立に支持できる手掛かり | 使っていない。実データの W_role（定形・開き手の役割）は研究者側の Level 0 の評価で、学習者の入力ではない |
| O2・O3・O4 | 使っていない（C5・C6 の oracle だけ O4 相当） |

## 3. 学習者 A* と与えたもの

| 構成要素 | 内容 | 学習か事前か |
|---|---|---|
| 型の手掛かり | 文頭語・文末記号 | 観測（O0） |
| 不変量空間 | Parikh 差の零空間 | 学習（厳密） |
| 重みの選択 | b_g ≥ 1、文末記号の重み 0、L1 最小（S4）または共有最大（S5） | **事前の偏り**（`05`。語彙に依存して失敗） |
| 境界 | 最初の正到達点 | 選んだ重みから計算 |
| 名詞句クラス | 充填部の 2-局所 ∩ 釣り合い | 学習（定理 X） |
| 述語クラス | 同上 | 学習（ただし L(VP) を超える。`06` §4） |
| 疑問文テンプレート | Agr · X̂ · Ŷ · ? | **事前に強制**（訓練の疑問文で被覆を確認） |
| C の除外 | Round 4 定理 R | 統計的な選択 |

## 4. 目標と保証の区別

- 支持集合（どの文字列が文法的か）：定理 X・Q はこれについてのもの。
- 確率：Round 4 の PFM と定理 R だけ。
- 変換（平叙文と疑問文の対応）：O0 では学習目標にしていない。
- 保証の種類：定理 X は「網羅した有限正例のもとで、ただ一つの仮説（Loc ∩ Bal）が正確」。`05` は「全ての整合する不変量」と「最小ノルムの全解」についての結果。実験 B は「選んだ一つのモデル」と「同点の全解」の両方を報告した。

---

<!-- file: 04_I0_BOUNDARY_LEMMA.md -->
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

---

<!-- file: 05_I1_LEARNING_INVARIANTS.md -->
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

---

<!-- file: 06_I2_DISTRIBUTIONAL_BOUNDARIES_AND_X.md -->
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

---

<!-- file: 07_I3_TRANSFER_TO_POS.md -->
# 07 I3：複数の POS 現象への接続

## 1. 助動詞前置 [CONDITIONAL：w* の選択を仮定]

訓練から D_Q（主語が助動詞を含む極性疑問）を除く。学習者 A* は次の順に情報を得る。
1. 不変量空間（O0、厳密計算）。
2. **偏りによる w* の選択**（`05`。未解決）。
3. 境界と充填部（補題 I0.2）。
4. 名詞句クラス（定理 X、bigram の網羅）。
5. 共有テンプレート（B_U：疑問文と平叙文で主語クラスを共有）。
6. H の生成と L の除外（定理 Q）。
7. C の除外（Round 4 定理 R：分割の利得が費用を下回る。実データでは BIC、Beta 周辺尤度、NML のいずれでも合併を支持。`01` §3）。

**共有の選択**：今回の A* では共有テンプレートは**事前に強制**した。代わりに「訓練の疑問文が Agr · X̂ · Ŷ · ? に分解できる（296–298/300）」ことを確認して採用している。共有しない学習者（疑問文だけの局所＋カウンタ言語）は、すべての条件で D_Q を一つも生成しなかった（C、`11`）。共有を MDL で選ぶ形式化（共有テンプレートの記述長と、疑問文専用の bigram 集合の記述長の比較）は未実施。

**変換との関係**：O0 には平叙文と疑問文の対がない。A* が学ぶのは疑問文の**文字列集合**であり、「平叙文の主節 Agr を前に出す」という変換の対応は学習目標に含まれない。

## 2. 一致 [PROVED IN THIS RUN（反例と命題）]

- 境界 w* がわかれば主語の範囲がわかり、その主語の上で数の読み出しを学べる。しかし文単位の NEAREST（動詞に最も近い名詞）は、主語の範囲を使わずに非診断データのすべてに合う（`01` 命題 2.1）。NEAREST を否定するのは平叙文の直接証拠（大人の発話で約 77 件）だけ。**英語の一致の学習は、直接証拠で説明できる。境界の検出も一様性もいらない**（Round 4 の観測を確認）。
- **境界がわかっても主要部は決まらない [COUNTEREXAMPLE]**：
  - (i) 複合語 "the golf balls are"：主語の範囲は正しいが、fn（最初の名詞 golf）は主要部ではない。
  - (ii) 量化主語 "a lot of tiles were"：範囲は正しいが、動詞は意味上の数（補部 tiles）と一致する。
  - (iii) 等位主語 "the key and the cup are"：主要部は一つではなく、数は等位から決まる。
  
  いずれも主語の境界という情報では区別できない。主要部の同定には別の情報（語順の型・意味）が要る。
- 一致は今回、**対照現象**として扱う。英語の子ども向け発話では強い POS の事例ではない。

## 3. 島制約（第三の現象）[PROVED：カウンタだけでは不十分。学習可能性は未達]

**命題 3.1（同じ深さの補文と関係節）。** 次の二つは w* の接頭辞和の列が同じで、Parikh ベクトルも think/see の違いだけである。
- 補文（抽出可）：what did you think that the boy saw ?
- 関係節（島）：what did you see the boy that saw ?

w*（did を +1、that を −1、saw を +1 とする）での接頭辞和は、前者が 0, 1, 1, 1, 0, 0, 0, 1、後者が 0, 1, 1, 1, 1, 1, 0, 1。カウンタの最大の深さと末尾の値は同じ（深さ 1 の埋め込みの中の空所）。深さだけを見る規則は二つを区別できない。
**区別に要る情報**：that の**左隣**（動詞 think か名詞 boy か）。これは 2-局所の情報で、§`06` 4 の「that の二つの型」と同じ問題である。Pearl & Sprouse（2013）の学習器が容器ノードの列を使うのは、この型の情報を構造として与えていることにあたる（要旨と講義資料の範囲での理解、[ABSTRACT ONLY]）。
**学習可能性**：型が区別できたとしても、「関係節の内部からの抽出」が許されないことを正例から学ぶには、不在の情報量 Γ（Round 4 定理 R）を測る必要がある。空所の注釈のある子ども向け発話のデータがないので、今回は**未達**。

## 4. 事前知識の会計（依頼書 §6.4）

| 定理・結果 | 観測 | 仮説族 | 学習した情報 | 研究者だけが使った情報 | 目標 | 保証 | コスト |
|---|---|---|---|---|---|---|---|
| 命題 1.2・定理 1.4（`05`） | 文字列＋型の手掛かり（文頭語・文末記号） | アフィン不変量（語ごとの整数重み） | 不変量空間 | 文法（基底の検証） | 不変量 | 空間は全整合モデル（厳密）。選択は最小 L1 の全解 | 600 文、有理数の消去 |
| 補題 I0.1・I0.2 | 文字列 | 加法的カウンタ | なし（w* を与える） | 主節位置（評価） | 境界 | 全文について（証明） | — |
| 定理 X | 充填部の文字列 | 2-局所 ∩ カウンタ | bigram 集合 | 文法（評価） | 支持集合（L(NP)↓） | 網羅のもとで正確（証明） | 44 bigram の証人 |
| 定理 Q | 文字列＋型の手掛かり | 共有テンプレート | 名詞句・述語クラス | H/L 文の構成（評価） | 生成（H/L） | 網羅と w* のもとで全テスト文（証明） | — |
| 命題 4.1・述語の反例 | 充填部の文字列 | k-局所 ∩ 1 または 2 カウンタ | — | 文法（評価） | 支持集合 | 不可能（反例） | — |
| 一致（§2） | 文字列（数の語彙は単純主語から） | 文単位の線形規則と主語の読み出し | — | 主要部（評価） | 予測 | 直接証拠がない限り非識別 | — |
| 島（§3） | 文字列 | カウンタ | — | — | 容認性 | 不可能（カウンタのみ）、学習は未達 | — |

**与えたもの**：文の型の手掛かり（端）、文末記号の重みを 0 にする制約、w* の選択（主結果では与えた。学習版は `05` で未解決）、共有テンプレート、k = 2 の局所性。構文木、正解の境界、変換の対、品詞は与えていない。**「構文木を与えない」は「構造的な事前知識がない」ことと同じではない**：that を開き手、Agr と saw を閉じ手とみなす w* そのものが、構造的な知識の符号化である。

---

<!-- file: 08_COUNTERMODELS_AND_IMPOSSIBILITY.md -->
# 08 反モデルと不可能性

| # | 主張 | ラベル | 場所 |
|---|---|---|---|
| 1 | H と L はクラス水準で同じ Parikh ベクトルをもち、加法的重みの和と接頭辞和の任意の上下界では充填部を区別できない | [PROVED IN THIS RUN] | `04` 命題 I0.3 |
| 2 | 𝔄⁺ の不変量空間には、和が 1 の保存則が少なくとも三つ（節・名詞句・述語の数え上げ）あり、境界の予測が異なる。不変量空間だけからは境界は決まらない | [PROVED IN THIS RUN] | `05` 命題 1.2, 1.3 |
| 3 | L1 最小（語ごとの重み）は語彙の大きさに依存し、Agr 語が多いと誤った保存則を選ぶ | [PROVED IN THIS RUN] | `05` 定理 1.4 |
| 4 | 文末記号の重みを 0 にする制約がないと、自明な保存則（文末記号の数）が常に最小になる | [PROVED]（L1 = 2 で最小） | `05` §2 |
| 5 | 分布的な選択 S5 の同点の勝者には、疑問文を一つも生成しない重みが含まれる | [EXPERIMENT ONLY] | `05` §3、`11` |
| 6 | 文全体の 2-局所モデル（共有なし）は、主語が主語関係節で終わる H の疑問文を生成しない：接合部の bigram (Pred, 述語の頭) は D_Q の中でしか起こらない | [PROVED IN THIS RUN] | 下の命題 6.1 |
| 7 | 述語クラスは、k ≤ 3 の局所 ∩ 一つのカウンタでも、二つの独立した型付きカウンタでも表せない | [COUNTEREXAMPLE]（手で確認） | `06` §4 |
| 8 | 境界がわかっても主要部は決まらない（複合語・量化・等位） | [COUNTEREXAMPLE] | `07` §2 |
| 9 | 同じ深さの補文と関係節はカウンタで区別できない | [PROVED IN THIS RUN] | `07` §3 |
| 10 | 平叙文の非診断データは NEAREST と HEAD を区別しない | [PROVED IN THIS RUN] | `01` 命題 2.1 |
| 11 | Round 4 U2 の反例（観測済みセル数） | [COUNTEREXAMPLE] | `01` §1 |
| 12 | D_Q を除いた二世界 w_H と w_L は訓練分布が同一で、どんな学習者も両方で正しくなれない | [KNOWN]（二点法） | Round 1 |

## 命題 6.1（English）

In 𝔄 (VP = Pred), let x be a DECL whose subject u ends with a subject relative "that a p". Its H question a′ u p′ ? contains the bigram (p, p′) with p, p′ ∈ Pred. No sentence of L(𝔄) \ D_Q contains two adjacent Pred tokens. Hence no k-local language (k ≥ 2) learned from non-diagnostic sentences contains the H question; such a learner predicts C for these questions.
*Proof.* In 𝔄 a Pred token is preceded by an Agr. It is followed by ".", by "?", or, inside an NP, by P, that, or saw. A Pred followed by a Pred arises only when an NP ending in a subject relative is followed by a VP, i.e. only in questions whose subject ends with a subject relative; all of these are in D_Q. ∎
In 𝔄⁺ the same holds with p′ replaced by the first word of the VP. The experiment's C0 accepted 41–43% of the H questions, namely those whose subject relative is not subject-final (`11`).

## 観測同値性と、何がそれを壊すか

| 二世界 | 同一なもの | 壊す情報 |
|---|---|---|
| w_H と w_L（D_Q を除く） | 文字列の分布全体 | D_Q の例、または偏り（共有テンプレート ＋ 2-局所の名詞句クラス） |
| w_HEAD と w_NEAREST（D_A を除く） | 文字列の分布全体 | 平叙文の直接証拠（実データにある） |
| 補文と関係節の抽出（島） | カウンタの値 | that の左隣（2-局所）、ただし学習には不在の情報量が必要 |
| w* と v_I（境界） | 不変量の満たし方（どちらも全文で和 1） | 偏り（`05`）。今回の候補の中に、語彙の大きさに依存しないものはなかった |

## Gold 型の障壁

任意の CFL・計算可能な言語の正例からの同定は主張しない [KNOWN]。定理 X・Q は、固定した文法族 𝔄⁺ と正しい w* のもとでの結果である。

---

<!-- file: 09_SAMPLE_AND_COMPUTATIONAL_COMPLEXITY.md -->
# 09 標本量と計算量

## 1. 不変量空間

- 差の行列の階数 r = |Σ| − dim（𝔄⁺、T3：20 − 5 = 15）。必要な独立な差ベクトルは r 本。証人の構成：語の置換の対（各クラスで |クラス| − 1 本：Agr 2、名詞 3、Pred 1、P 1）、句の挿入の対（PP、主語関係節、目的語関係節、see NP、think that S0、文の型の間：OBJ・EXIST・Q）で、合計 r 本を作れる。各証人は長さ 10 程度の文の対。[PROVED（構成）]
- **自然な標本での量**：語の置換の対は、子ども向け発話では「一語だけ違う発話」が頻繁なので起こりやすいと予想されるが、測っていない。ランクを満たす証人が存在することは、それが子どもの入力で頻繁に起こることを意味しない。
- 計算：有理数の消去は O(r²|Σ|) 回の演算（多項式）。**選択**（整数・符号・ノルム最小）は整数計画で、一般には NP 困難。今回は係数 [−2, 2] の全列挙（5^dim 個、T3 で 3,124）。

## 2. 名詞句クラス（定理 X）

- 特徴標本：bigram 集合の網羅。𝔄⁺ の語彙で 44 個、クラス水準で 14 個。各 bigram の最短の証人は長さ ≤ 9 の名詞句（例：(saw, saw) には "the N that the N that the N saw saw" が要る）。総長は 44 × 9 ≈ 400 語以下。
- **深さとの関係**：深さ 1 の訓練では 12 個の bigram（関係節の末尾の後に前置詞句・関係節が続く接合部）が欠け、深さ 4 の名詞句の 31% を生成できなかった。深さ 2 の訓練で網羅された（`11`）。必要な深さは文法の大きさで決まる定数（ここでは 2）。
- 2-局所言語の学習は線形時間。Bal の判定も線形。

## 3. 自然データでの率（実測は一部のみ）

| 量 | 実測 |
|---|---|
| 節の数え上げの成立（和 = 1）、平叙文 | 役割重みで 78.4%、語形重みで 64.4%（`10`） |
| 最初の正到達点 = 主節の定形語 | 94.3%（役割）、93.3%（語形）。単純な FIRST 規則は 96.3% |
| 複雑主語での境界 | 76.7%（役割）、67.9%（語形）、FIRST 66.9% |
| 関係節の末尾の接合部（(Pred, P) など）の頻度 | 未測定 |

## 4. 分離

指数対多項式の分離は**示していない**。定理 X の特徴標本は文法の大きさに比例する。共有なしの学習者は D_Q を生成しない（命題 6.1）ので、その比較は「有限 対 無限（どれだけ見ても生成しない）」という質的な差になる。ただしこれは仮説空間の違い（共有の有無）による差で、同じ仮説空間での標本量の分離ではない。

---

<!-- file: 10_CORPUS_AUDIT.md -->
# 10 コーパス監査：節の数え上げは実際の発話で成り立つか

研究者側の計数。UD 解析は評価と、重みの「役割版」（Level 0）の定義だけに使う。学習者には与えない。

## 1. 資料と単位

UD-CHILDES silver `c313f5f`（CC BY-SA 4.0、再配布なし）。gold `9735fe4` は今回使っていない。Round 4 と同じ重複除去（sent_id）と話者分類（大人）。分割：Brown・Kuczaj・Weist・Braunwald を語形重みの推定に、Providence・Thomas を評価に使う（コーパス単位の分離）。子の識別子がないので子別の結論は出さない。

事前固定：`code/corpus_r5.py` の docstring（commit `ef5184b` で固定し、その後に実行した）。事後の追加：`code/corpus_r5_baseline.py`（FIRST 規則との比較、断片の数）。

## 2. 重み

- W_role（Level 0、研究者側）：定形（VerbForm=Fin）の AUX・VERB に +1、従属接続詞（SCONJ）と関係詞に −1。
- W_form（学習者が持ちうる語形ごとの重み）：訓練コーパスで、その語形の出現の過半数が定形なら +1、過半数が開き手なら −1。829 語形が非零（+1 が 812、−1 が 17）。**that は 0**（指示詞・代名詞・補文標識・関係詞の兼用で、どれも過半数にならない）。when・who・which も 0。

## 3. 結果（評価：大人の平叙文 111,776 件、句読点を除き 3 語以上）

| 指標 | W_role | W_form | FIRST（最初の定形語） |
|---|---:|---:|---:|
| 和 = 1 | 78.4% | 64.4% | — |
| 最初の正到達点 = 主節の定形語 | 94.3% | 93.3% | 96.3% |
| 同、後置修飾のある複雑主語（601 件） | 76.7% | 67.9% | 66.9% |

- 全体では FIRST のほうが高い。カウンタの失敗 6,391 件のうち 3,280 件は従属接続詞で始まる断片（"Because it's really cold."）で、主節がなく和が 0 になる。評価の定義（解析器が選ぶ「主節」）との不一致でもある。
- 複雑主語では、カウンタ（役割版）が FIRST を約 10 ポイント上回る。語形版は that の重みが 0 になるため FIRST と同程度に落ちる。
- 二つの規則が異なる 5,589 件のうち、カウンタが正しいのは 1,475 件。

## 4. 失敗の型（W_role の失敗の無作為 30 件、`code/corpus_r5_output.txt`）

従属節だけの断片（because / if / when で始まる。17 件）、when の誤タグ（UD で ADV になり −1 にならない）、言い直し・挿入句（"But Pluto you're right is the smallest"）、主節の動詞がない発話（"Oh Jean that's lovely" は 's で正しく境界になるが、解析器の主節は別）、左方転位。**ゼロ関係詞**（"the toys you got"）は補題 I0 の想定外で、関係節の定形動詞で和が正になる。

## 5. 判定

- 節の数え上げは英語の大人の平叙文の約 8 割で厳密に成り立つ（役割版）。語形だけの重みでは 6 割台に下がる。
- 境界検出としては、単純な主語では FIRST と変わらず、複雑主語でだけ差が出る。その差は that などの開き手の重みに依存する。that の重みを語形から決められないことが、実データでの主な障害である。
- 玩具文法の補題 I0 を人間の学習の説明に広げることはできない。必要なのは (i) 開き手の型の同定（that の用法の区別、ゼロ関係詞の検出）、(ii) 断片と従属節の扱い。これらには韻律・意味など O1/O2 の手掛かりが要る可能性がある [CONJECTURE]。

---

<!-- file: 11_EXPERIMENTS.md -->
# 11 実験

## 0. 事前固定（実行前に commit。研究内部の事前固定）

### 0.1 文法 𝔄⁺（評価者だけが使う。学習者には文字列だけを渡す）

語彙（互いに素）：the；N_s = {key, boy}、N_p = {keys, boys}；P = {of, on}；that；Agr_s = {is}、Agr_p = {are}、中立の can；Pred = {here, red}；see（他動詞、Agr の後の非定形）；think（補文をとる動詞、非定形）；saw（定形の過去形。目的語関係節と OBJ 文の主動詞を兼ねる）；I；there；. ；?

```
NP_n → the N_n | NP_n PP | NP_n RC_n          PP → P NP_m
RC_n → that Agr_n Pred | that NP_m saw
VP   → Pred | see NP_m | think that S0         S0 → NP_n Agr_n VP
DECL : NP_n Agr_n VP .      Q : Agr_n NP_n VP ?      OBJ : I saw NP_m .      EXIST : there Agr_n NP_n .   (EXIST の Agr は is/are)
```
𝔄（Round 4）は VP → Pred に限った部分。診断：D_Q = 主語が Agr を含む Q。D_A = 主語の先頭名詞と最後の名詞の数が異なり Agr ∈ {is, are} の DECL。

### 0.2 実験 A：不変量空間

1. 深さを制限した 𝔄⁺ から乱数で文を生成（seed 20261204）。訓練 = D_Q と D_A を除く文。
2. 文の型の手掛かり 3 通り：T1 = 最初の語と文末記号（O0 で観測できる端）、T2 = 文末記号だけ、T3 = すべてを一つの型に。
3. 型ごとに、同じ型の文の Parikh ベクトルの差から行列を作り、有理数で厳密に零空間を求める（sympy）。アフィン定数 b_g は型ごとの未知数。次元、基底、目標重み w*（that = −1、is/are/can/saw = +1、他 0）が含まれるか、nuisance 不変量を記録。
4. 零空間の整数点を、簡約した基底の係数 [−2, 2] で全列挙。各 w について、平叙文の「最初に接頭辞和が正になる位置」を主節の Agr と比べる（評価者側）。評価文は訓練と同じ分布の 2,000 文と、訓練より深い 500 文。
5. 選択原理（結果を見る前に固定。いずれも主節位置を参照しない）：
   - S1：すべての型で b_g ≥ 1 の w のうち L1 ノルム最小。
   - S2：同条件で台（非零の語の数）最小。
   - S3：S1 に「すべての訓練文で、すべての接頭辞和 ≤ b_g（＝すべての接尾辞和 ≥ 0）」を加える（ballot 条件）。
   - S4：S3 に「文末記号の重み 0」を加える。
   各原理で、同点の全解の予測が一致するか（全解の一致率）、正しい境界の率、未決定（正にならない）を報告する。

### 0.3 実験 A′：H/L の充填部

w* と、境界が正しい全ての w について、H の充填部（the boy that is red）と L の充填部（the boy that red can）の和と接頭辞和の条件を比べる。

### 0.4 実験 B：境界・充填部クラス・疑問文の生成

学習者 A*（すべて O0 の文字列から）：
1. 実験 A の選択原理 S4 で w を選ぶ（S4 が未決定なら、その旨を報告して全解で予測）。
2. 平叙文を最初の正到達点で「主語｜Agr｜述語」に分ける。OBJ は最初の正到達点の後ろを充填部とする。
3. 充填部の集合から、語の bigram 集合 B、開始語集合、終了語集合を求め、X̂ = {u : 開始語・終了語・bigram が観測済み、w(u) = 0、すべての接頭辞和 ≤ 0} とする。述語も同様に Ŷ（和 0、接頭辞和 ≤ 0）。
4. 疑問文の型：単純な疑問文が Agr · X̂ · Ŷ · ? に分解できるかを調べ、できれば共有テンプレートを採用（C3）。共有しない学習者（C4）は疑問文だけから bigram 集合を作り、疑問文全体をその 2-局所言語で生成する。
5. 評価：D_Q の H 文・L 文がそれぞれ生成されるか（H / L / 両方 / どちらもなし = C）。D_A の一致は、主語充填部の fn と、文単位の NEAREST を比較（直接証拠を入れる／入れない）。

条件（依頼書 §7.2）：C0 = 文全体の bigram 言語（局所モデル）。C1 = w のみ（境界だけ、充填部の局所制約なし）。C2 = C1 ＋ 充填部の bigram 制約。C3 = C2 ＋ 共有テンプレート。C4 = 共有なし。C5 = w* を与える oracle。C6 = 真の L(NP) を与える oracle。C7 = 敵対的データ（saw の二役、that の補文用法と関係節用法の重複を含む 𝔄⁺ そのもの、および語彙の再命名）。訓練の深さ ≤ 1 と ≤ 2、テストは深さ 3。seed 20261204、+1、+2。

### 0.5 実験 X：X̂ と L(NP) の比較

長さ ≤ 11 の全文字列（X̂ の bigram グラフ上の DFS）について、X̂ と L(NP)（評価者の構文解析器）を比べる。完全一致か、一致の素性を無視したときの一致か、最小の反例。

## 1. 結果 [EXPERIMENT ONLY：合成データ。自然言語の証明には数えない。有限の検査で任意深さを証明したことにはしない]

### 1.1 実験 A（事前固定どおり）— `code/expA_invariants_output.txt`

| 型の手掛かり | 次元 | w* を含むか | S1 | S2 | S3 | S4 |
|---|---:|---|---|---|---|---|
| T1（文頭語＋文末記号） | 8 | はい | 文末記号の数（境界 0/500） | 同（同点 4） | 同 | **w* が唯一（500/500、深い文 500/500）** |
| T2（文末記号） | 6 | はい | 同上 | 同上 | 同上 | **w* が唯一** |
| T3（一つの型） | 5 | はい | 同上 | 同上 | 同上 | **w* が唯一** |

係数 [−2, 2] の整数候補のうち、すべての平叙文で境界が正しいものは T1 で 21,250/390,624、T3 で 170/3,124。H と L の充填部はどちらも和 0・接頭辞和 ≤ 0（実験 A′）。

### 1.2 実験 A2（**事後の探索**）— `code/expA2_selection_output.txt`

S4（L1 最小）の語彙依存性：Agr 語を 11 にすると誤った保存則が選ばれ、正答率 0。S5（境界の左右の共有）は同点 10（基本）・13（拡大）で、拡大語彙では正答率 0.723 の解を含む。

### 1.3 実験 X — `code/expX_xhat_output.txt`、事後の追加 `code/expX_vp_output.txt`

| 訓練の深さ | bigram | X̂ の文字列（長さ ≤ 11） | L(NP)↓ でないもの | 数の一致を考えると誤り | 深さ 4 の名詞句で X̂ にないもの |
|---|---:|---:|---:|---:|---:|
| ≤ 1 | 32 | 4,364 | 0 | 168 | 918 / 2,997 |
| ≤ 2 | 44 | 12,636 | 0 | 3,320 | 0 / 2,997 |

述語クラス（事後）：2-局所 ∩ カウンタは深さ 2 で 8,368 文字列中 5,938 が L(VP) 外。3-局所でも 3,452 中 1,812。二つの型付きカウンタを加えても 6,296 中 112（深さ 2）、8,289 中 1,040（深さ 3）。名詞句はどの版でも誤り 0。

### 1.4 実験 B — `code/expB_generalization_output.txt`

テスト：深さ 3 の平叙文から作った、主語が主語関係節を含む H と L の疑問文 300 組（3 seed）。

| 条件 | 訓練の深さ ≤ 1 | 訓練の深さ ≤ 2 |
|---|---|---|
| C0 文全体の bigram | C 300 | H 123–128、C 172–177 |
| C1 カウンタ＋開始・終了語（局所制約なし） | H 274–280、C 20–26 | H 300 |
| C2（= C4）共有なし（疑問文だけの局所＋カウンタ） | C 300 | C 300 |
| C3 共有テンプレート（w* を与える） | H 59–74、C 226–241 | H 266–271、C 29–34 |
| C5 w* の oracle | C3 と同じ | C3 と同じ |
| C6 真の L(NP) の oracle | H 211–218 | H 266–271 |
| C7 学習した w（S5 の同点の勝者すべて） | — | 基本語彙：10 個中 6 個は C3 と同じ、4 個は C 300。拡大語彙：13 個中 6 個は H 195、7 個は C 300 |

- **L はどの条件でも一度も生成されなかった**（C1 では終了語の制約で、C3 では bigram (that, Pred) の不在で除外）。
- C3 の残りの C は、C6（名詞句の oracle）でも同じ数なので、述語クラス Ŷ の網羅不足（テストの述語が訓練より深い）による。
- 共有なし（C2）は D_Q をまったく生成しない（命題 6.1 の実例）。
- 学習した重みでは、同点の勝者のうちほぼ半分で何も生成されない（I1 が未解決であることの実例）。

### 1.5 実験 C（Round 4 の回帰）— `code/r4_regression_output.txt`

U2 の反例を再現（L(ln) − L(fn) = −0.916）。固定セル版と、両方の値を観測した版では fn が勝つ（+1.386）。定理 R：λ = 0.48 で Γ = 174 の例。二枠のコーパス計算で、BIC・Beta 周辺尤度・NML のすべてが合併を支持。

## 2. 依存と再現

Python 3 標準ライブラリ ＋ sympy 1.14.0。`PYTHONDONTWRITEBYTECODE=1 python3 code/<script>.py > code/<script>_output.txt`（コーパスのスクリプトは silver のディレクトリを引数に取る）。seed はすべて 20261204 から派生。最後に全スクリプトを再実行し、出力の一致を確認した（`00`）。


---

<!-- file: 12_ADVERSARIAL_AUDIT.md -->
# 12 敵対的監査

同じモデル・同じセッションによる**自己監査**。別のエージェントや別のモデルには依頼していない。独立した査読ではない。

## 半群・形式言語理論の査読者として

1. **重みの存在・一意性**：w* は 𝔄⁺ の不変量（補題 I0.1）。一意ではない（`05` 命題 1.2：5 次元）。L1 最小での一意性は基本語彙だけ（定理 1.4(b)、手で証明）。
2. **空語・接頭辞**：Bal は空でない文字列について定義した（Loc は Σ⁺）。π_0 = 0 を含む。
3. **語彙の曖昧性**：saw と that の二役を含めた。名詞句では無害、述語では失敗（`06` §4）。
4. **量化**：定理 X は L(NP)↓ と Loc ∩ Bal の集合の等号で、すべての長さについて成り立つ（帰納法）。計算は長さ ≤ 11 の確認にすぎない。
5. **計算量**：選択は整数計画（一般に NP 困難）。今回は有界な全列挙。

## 文法推論の査読者として

6. **正例のみか**：はい。所属質問・負例は使っていない。ただし w* の選択に事前の偏り（文末記号の重み 0 など）がある。
7. **有限同定か極限同定か**：定理 X は「網羅した有限標本で正確」（特徴標本）。正例の列が網羅に達した時点で以後変わらないので、固定文法族 𝔄⁺ の中での極限同定の形。
8. **対象依存の仮定**：(a) 開き手と閉じ手が**語として見える**こと（that、Agr、saw）。英語ではゼロ関係詞があり成り立たない。(b) 名詞句の bigram が 2-局所で十分なこと（𝔄⁺ の名詞句では成り立ち、述語では成り立たない）。**閉じ括弧が単語で明示される形式言語の結果であり、自然言語の階層構造の獲得とは主張しない**。
9. **特徴標本と自然な標本**：bigram の網羅には「関係節の末尾の後に前置詞句が来る」などの接合部の例が必要。実データでの頻度は測っていない。

## 統計の査読者として

10. **U のセル数**：Round 4 の U2 は撤回した（`01`）。
11. **R の閾値**：「λ を超えるときだけ」を「Γ が Δκ を超えるとき、かつそのときに限る」に訂正した。BIC に加えて Beta 周辺尤度と NML で確認した（二枠の部分計算）。
12. **符号の公平性**：S1–S4 は事前に固定した。S5 は事後で、その旨を記録した。実験 B の C7 は同点の全解を報告した。
13. **評価の分割**：コーパスはコーパス単位で訓練と評価を分けた。合成実験は seed と深さで分けた。多重比較の補正はしていない（検定をしていないため）。

## 理論言語学の査読者として

14. **本当に構造依存性か**：定理 Q は「L を除外し H を生成する」ことを示すが、その根拠は (a) w* という節の数え上げ（that を開き手とみなす語彙的な知識）と、(b) 主語クラスを疑問文と共有するテンプレートである。(b) は構造依存性の仮定の一部（主語という構成素が両方の枠で同じ）。(a) は、構造を語の重みの形で与えていることになりうる。w* を学習できなかったので、**構造の起源は未解決**。
15. **別の線形規則で説明できないか**：L の除外は 2-局所の事実（that の直後に Pred が来ない）で起きた。これは線形の情報である。H の生成は名詞句クラスの共有による。線形の規則（FIRST）は実データの単純な主語では 96% 正しい。
16. **非診断的証拠の定義が候補によって変わらないか**：D_Q と D_A は文法で定義し、すべての条件で同じものを除いた。
17. **人間の能力との整合**：一致の attraction、助動詞重複の誤り、島の段階的な容認性は扱っていない。

## 監査の結論

- 正しい主張：Round 4 の訂正、補題 I0、命題 I0.3（加法的な情報の限界）、命題 1.2・1.3・定理 1.4（不変量空間の非一意性と単純さの語彙依存性）、定理 X、定理 Q（w* と網羅の仮定のもと）、命題 6.1、述語クラスの反例、命題 3.1（島）。
- 誇張の危険：「代数的不変量から構造が創発した」。**不変量の空間は学べたが、境界を決める不変量は選べなかった**。定理 X・Q は正しい重みを与えたうえでの結果である。
- 最大の未解決：開き手・閉じ手の**型**（どの語のどの出現が何を開き何を閉じるか）を正例から学ぶこと。I1 の重みの選択も、述語クラスの失敗も、島の区別も、この一点に帰着する。

---

<!-- file: 13_FINAL_ASSESSMENT.md -->
# 13 最終評価

点数は自己評価であり、成功確率ではない。

## 1. 主問いへの答え

**問い**：統語構造をあらかじめ教えなくても、経験した文字列に内在する代数的な規則性から、未経験の文法現象に必要な構造情報を学べるか。

**今回の答え（𝔄⁺ の範囲）**：部分的に「いいえ」。
- **学べたもの**：アフィン不変量の空間（厳密）。正しい重みがあれば、名詞句言語全体（定理 X）。H の生成と L の除外（定理 Q）。
- **学べなかったもの**：どの不変量が節の境界を表すか（I1）。空間には節・名詞句・述語の三つの保存則があり、データはそれらを区別しない。単純さの偏り（L1 最小）は語彙の大きさ次第で誤った保存則を選び、自然な語彙では誤る（定理 1.4）。
- **足りない情報を数学的に特定した**：開き手・閉じ手の**型**。同じ語（that）の出現ごとに、それが何を開き何で閉じられるか。この一点が、(i) 重みの選択、(ii) 述語クラスの失敗（`06` §4）、(iii) 島での補文と関係節の区別（`07` §3）の三つすべての原因になっている。加法的な不変量（可換モノイド）はこの型を表せない（命題 I0.3、命題 4.1）。

## 2. Level の判定（依頼書 §9）

| Level | 達成 |
|---|---|
| 0：正しい重みで境界がわかる | 達成（補題 I0） |
| 1：正例から重みの候補を計算できる | 達成（不変量空間） |
| 2：全ての整合候補（または全最小費用候補）が正しい境界を回復する必要十分条件 | **未達**。L1 最小は基本語彙でだけ一意（定理 1.4(b)）。一般には反例（1.4(c)） |
| 3：同じ原理で NP の支持集合と H/L/C、一致の競合 | 重みを与えれば NP と H/L は達成（定理 X, Q）。C は Round 4 定理 R。一致は直接証拠で決まり、境界の原理は効かない |
| 4：一般の文法族と特徴データの上下界 | 未達 |

## 3. 採点

| 項目 | 配点 | (i) 証明・検証済みのみ | (ii) 次の旗艦が成功し実データと照合できた場合 | (iii) 継続の妥当性 |
|---|---:|---:|---:|---:|
| 根本問題への回答 | 30 | 15 | 22 | 18 |
| 実現象への説明力 | 25 | 11 | 17 | 13 |
| 数学的定理の強さ | 20 | 9 | 14 | 11 |
| 新規性 | 15 | 8 | 11 | 9 |
| 実現可能性 | 10 | 8 | 6 | 7 |
| **合計** | 100 | **51** | **70** | **58** |

過去の自己評価：R1 47/64/50、R2 52/63/56、R3 54/68/60、R4 60/73/65。**R4 の (i) は U2 の撤回などを反映して 55 に訂正**（`01` §4）。

理由：
- (i) 根本問題：不変量だけでは構造が出ないことと、足りない情報（括弧の型）を特定した。否定的な結果として価値があるが、POS への肯定的な答えではない。
- (i) 現象：前置では H/L を区別できた（重みを与えれば）。一致は対照にとどまり、島は未達。実データでは節の数え上げが平叙文の 78% で成り立ち、複雑主語では FIRST より境界が正確だった。しかし that の重みを語形から決められなかった。
- (i) 数学：定理 X（帰納法による集合の等号）、定理 1.4（整数最適化の手計算）、命題群。いずれも初等的。
- (i) 新規性：個々の道具は既知。不変量空間の非一意性と語彙依存性、名詞句と述語の対比は、今回の検索の範囲では先行研究に見当たらない。

## 4. TCS #1 との比較

| 観点 | TCS #1 | Round 5 |
|---|---|---|
| 一般性 | 任意の明示的な有限モノイド準同型に対する CFL のクラス | 固定した玩具文法 𝔄⁺ |
| 数学の深さ | 極限同定の完全な証明、線形部分クラスの多項式上界 | 初等的な帰納法と整数最適化 |
| 言語学への直接性 | 間接的（形式言語の学習可能性） | 直接的（助動詞前置の H/L、一致、島、実データ） |
| 完成度 | 投稿済みの改訂稿 | 探索段階。主要な矢印（重みの選択）が未解決 |

一般性・深さ・完成度では TCS #1 が明らかに上。言語学への直接性では Round 5 が上。

## 5. 判定：**方向転換**

今回の数学ルート（Parikh・加法的な不変量から境界を学ぶ）は、I1 で閉じなかった。述語クラスでは一種類のカウンタでは原理的に足りない。続けるべき対象は「加法的な不変量」ではなく、**型つきの括弧（開き手・閉じ手の型）を正例から同定する問題**である。これは Project #2 の大目標を格下げする決定ではない。POS で「どの構造情報が経験から出ないか」を一点に絞った結果である。

---

<!-- file: 14_NEXT_PROMPT.md -->
# 14 次の一手：型つき括弧の正例からの同定

## 命題 T★

**成立すれば何が変わるか**：Round 5 で、加法的な不変量から構造が出ない原因は「同じ語の出現が、何を開き何で閉じられるか（括弧の型）」を決められないことだと特定した。T★ が成り立てば、括弧の型が**局所的な文脈の分布**から正例だけで決まり、その型から名詞句・述語の言語、境界、H/L が決まることになる。POS の問いは「括弧の型の局所的な手掛かりが子どもの入力にあるか」という測定可能な問いに置き換わる。成り立たなければ、括弧の型が経験から出ない構造情報の核心であることが、形式的に示される。

**設定**：アルファベット Σ。**局所的な型付け** τ は、語の出現にその前後の語の組（左右 1 語）から型を与える写像 τ : Σ × Σ × Σ → {open_1, …, open_m, close_1, …, close_m, neutral}。言語のクラス 𝒱(k, m) は、ある τ のもとで「k-局所 ∩ 型つき Dyck（m 種の括弧が正しく入れ子になる）」と書ける言語の族。𝔄⁺ では m = 2 の τ* がある。関係詞 that（名詞の後）、補文の that（think の後）、それを閉じる saw と Agr。

**主張**：τ に「(i) 訓練の全文を正しく入れ子にする、(ii) 誘導される言語が訓練を含む最小のもの」という条件を課す。このとき、𝔄⁺ のどの語彙の大きさについても、bigram と型の文脈を網羅する有限の正例 S が存在し、S と整合する τ のうち括弧の種類 m が最小のもの（同点は誘導言語の包含で比較）は、すべて τ* と同じ最外の節の境界を与える。さらに述語言語 L(VP) と L(NP) を正確に誘導する。

**仮定**：開き手は左右の文脈で決まる（that の左が名詞か think かで型が決まる）。ゼロ関係詞は含めない（含める版は次々回）。語彙の大きさは任意。

**反例候補**：
- 自明な型付け "the = open、名詞 = close"：すべての名詞句が深さ 1 の括弧になり、訓練の全文を正しく入れ子にする。これが m 最小（m = 1）で選ばれれば主張は偽。誘導言語の包含で負けるかを確かめる。
- v_I 型の数え上げ（the を開き手、前置詞・saw を閉じ手）に対応する型付け。
- 名詞句の内部と述語の頭の両方に現れる Pred（`06` §4 の "here of the boy"）。

**最初の手順**：𝔄⁺ の深さ ≤ 2 の訓練文について、左右 1 語の文脈で型を与えるすべての τ（m ≤ 2）を SAT で列挙する。条件は「訓練の全文が正しく入れ子になる」。各 τ が誘導する言語を、長さ ≤ 11 で L(𝔄⁺) と比較する。自明な型付けが残るなら、その最小の反例を記録し、どの追加条件（たとえば「閉じ手は定形の語に限る」という種類の偏り）で除けるかと、その偏りの言語学的な意味を検討する。

## 保存状況

`00_PROGRESS.md` を参照。

---

<!-- file: code/README.md -->
# Round 5 code

Python 3 standard library + sympy 1.14.0 (`pip install sympy`). Run with `PYTHONDONTWRITEBYTECODE=1` from this directory.

| script | purpose | pre-committed? | output |
|---|---|---|---|
| r4_regression.py | Round 4 U2 counterexample, Theorem R examples, Beta/NML checks | — (regression test) | r4_regression_output.txt |
| agreement_rivals.py | rival agreement rules on example sentences | — | agreement_rivals_output.txt |
| grammar.py | world A+ generator, evaluator recognisers, H/L question builders | spec 22580c9 | — |
| expA_invariants.py | exact invariant space (T1/T2/T3), integer candidates, principles S1–S4 | yes (22580c9) | expA_invariants_output.txt |
| expA2_selection.py | lexicon scaling and S5 | **exploratory** | expA2_selection_output.txt |
| expX_xhat.py | X-hat = 2-local ∩ counter vs L(NP) | yes | expX_xhat_output.txt |
| expX_vp.py | predicate class: 2-local, 3-local, two typed counters | **exploratory** | expX_vp_output.txt |
| expB_generalization.py | learner A*, conditions C0–C7 | yes | expB_generalization_output.txt |
| corpus_r5.py | clause counter on adult declaratives (silver) | yes (ef5184b) | corpus_r5_output.txt |
| corpus_r5_baseline.py | FIRST-finite baseline, fragment count | **exploratory** | corpus_r5_baseline_output.txt |

Corpus scripts take the silver directory as argument (`.../UD-CHILDES_silver`) and import Round 3/4 code. Data are not redistributed (CC BY-SA 4.0).
UD parses are used only by the researcher (evaluation and the Level-0 role weights); no learner sees them.

<!-- file: code/r4_regression_output.txt -->
```
== U2 counterexample (Round 5 brief, sec. 2.1)
  observed-cell BIC: L(ln)-L(fn) = -0.9163  (= 2 ln 2 - 0.5 ln 100 = -0.9163)  -> ln preferred: True
  fixed-cell BIC (4 cells for both): L(ln)-L(fn) = 1.3863  -> fn preferred
  anchored (one more simple plural Q): L(ln)-L(fn) = 1.3863 = sum n_c H(p_c) = 1.3863

== Theorem R: exact split gain, k=0 and k>0
  lambda = 0.476, Gamma = 173.983, -n1 ln(1-p(Q)) = 0.478  (Gamma >> lambda)
  corpus two-frame (k=1): Gamma = 1.188;  k=0: 3.334

== exact Bayesian and NML comparisons for the corpus split (two frames: DECL, POLAR)
  k_aux=1/67, k_noaux=28/536  Beta(1,1) marginal   log BF(split vs merged) = -1.941  (structural cost of the feature not included)
  k_aux=1/67, k_noaux=28/536  Beta(.5,.5) marginal log BF(split vs merged) = -1.123  (structural cost of the feature not included)
  k_aux=1/67, k_noaux=28/536  NML                  log BF(split vs merged) = -1.146  (structural cost of the feature not included)
  k_aux=0/66, k_noaux=28/536  Beta(1,1) marginal   log BF(split vs merged) = -0.757  (structural cost of the feature not included)
  k_aux=0/66, k_noaux=28/536  Beta(.5,.5) marginal log BF(split vs merged) = +0.723  (structural cost of the feature not included)
  k_aux=0/66, k_noaux=28/536  NML                  log BF(split vs merged) = +1.006  (structural cost of the feature not included)
  k_aux=1/67, k_noaux=17/536  Beta(1,1) marginal   log BF(split vs merged) = -2.793  (structural cost of the feature not included)
  k_aux=1/67, k_noaux=17/536  Beta(.5,.5) marginal log BF(split vs merged) = -1.965  (structural cost of the feature not included)
  k_aux=1/67, k_noaux=17/536  NML                  log BF(split vs merged) = -1.989  (structural cost of the feature not included)
```

<!-- file: code/expA_invariants_output.txt -->
```
== regime T1: types 4, vocabulary 20, invariant-space dim 8; target w* in space: True
   basis: {'.': 1}
   basis: {'?': 1}
   basis: {'I': 1}
   basis: {'are': 1, 'can': 1, 'is': 1, 'saw': 1, 'that': -1}
   basis: {'boy': 1, 'boys': 1, 'key': 1, 'keys': 1, 'the': -1}
   basis: {'here': 1, 'red': 1, 'saw': 1, 'see': 1, 'that': -1, 'think': 1}
   basis: {'of': 1, 'on': 1, 'saw': 1, 'see': 1, 'the': -1, 'think': 1}
   basis: {'there': 1}
   integer candidates (coefficients in [-2,2]): 390624; boundary on DECL: {'wrong': 369374, 'correct_same_and_deep': 21250}
   S1: 1 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 1}
       {'.': 1, '?': 1}  b: {('the', '.'): 1, ('AGR*', '?'): 1, ('I', '.'): 1, ('there', '.'): 1}
   S2: 4 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 4}
       {'.': 1, '?': 1}  b: {('the', '.'): 1, ('AGR*', '?'): 1, ('I', '.'): 1, ('there', '.'): 1}
       {'.': 1, '?': 2}  b: {('the', '.'): 1, ('AGR*', '?'): 2, ('I', '.'): 1, ('there', '.'): 1}
       {'.': 2, '?': 1}  b: {('the', '.'): 2, ('AGR*', '?'): 1, ('I', '.'): 2, ('there', '.'): 2}
       {'.': 2, '?': 2}  b: {('the', '.'): 2, ('AGR*', '?'): 2, ('I', '.'): 2, ('there', '.'): 2}
   S3: 1 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 1}
       {'.': 1, '?': 1}  b: {('the', '.'): 1, ('AGR*', '?'): 1, ('I', '.'): 1, ('there', '.'): 1}
   S4: 1 tied minimal candidates (value 5); boundary accuracy (same 500, deep 500) per winner: {(500, 500): 1}
       {'are': 1, 'can': 1, 'is': 1, 'saw': 1, 'that': -1}  b: {('the', '.'): 1, ('AGR*', '?'): 1, ('I', '.'): 1, ('there', '.'): 1}
== regime T2: types 2, vocabulary 20, invariant-space dim 6; target w* in space: True
   basis: {'.': 1}
   basis: {'?': 1}
   basis: {'I': 1, 'of': -1, 'on': -1, 'saw': -1, 'see': -1, 'the': 1, 'think': -1}
   basis: {'are': 1, 'can': 1, 'is': 1, 'saw': 1, 'that': -1}
   basis: {'boy': 1, 'boys': 1, 'key': 1, 'keys': 1, 'the': -1}
   basis: {'here': 1, 'red': 1, 'saw': 1, 'see': 1, 'that': -1, 'there': 1, 'think': 1}
   integer candidates (coefficients in [-2,2]): 15624; boundary on DECL: {'wrong': 14774, 'correct_same_and_deep': 850}
   S1: 1 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 1}
       {'.': 1, '?': 1}  b: {'.': 1, '?': 1}
   S2: 4 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 4}
       {'.': 1, '?': 1}  b: {'.': 1, '?': 1}
       {'.': 1, '?': 2}  b: {'.': 1, '?': 2}
       {'.': 2, '?': 1}  b: {'.': 2, '?': 1}
       {'.': 2, '?': 2}  b: {'.': 2, '?': 2}
   S3: 1 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 1}
       {'.': 1, '?': 1}  b: {'.': 1, '?': 1}
   S4: 1 tied minimal candidates (value 5); boundary accuracy (same 500, deep 500) per winner: {(500, 500): 1}
       {'are': 1, 'can': 1, 'is': 1, 'saw': 1, 'that': -1}  b: {'.': 1, '?': 1}
== regime T3: types 1, vocabulary 20, invariant-space dim 5; target w* in space: True
   basis: {'.': 1, '?': 1}
   basis: {'I': 1, 'of': -1, 'on': -1, 'saw': -1, 'see': -1, 'the': 1, 'think': -1}
   basis: {'are': 1, 'can': 1, 'is': 1, 'saw': 1, 'that': -1}
   basis: {'boy': 1, 'boys': 1, 'key': 1, 'keys': 1, 'the': -1}
   basis: {'here': 1, 'red': 1, 'saw': 1, 'see': 1, 'that': -1, 'there': 1, 'think': 1}
   integer candidates (coefficients in [-2,2]): 3124; boundary on DECL: {'wrong': 2954, 'correct_same_and_deep': 170}
   S1: 1 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 1}
       {'.': 1, '?': 1}  b: {'ALL': 1}
   S2: 2 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 2}
       {'.': 1, '?': 1}  b: {'ALL': 1}
       {'.': 2, '?': 2}  b: {'ALL': 2}
   S3: 1 tied minimal candidates (value 2); boundary accuracy (same 500, deep 500) per winner: {(0, 0): 1}
       {'.': 1, '?': 1}  b: {'ALL': 1}
   S4: 1 tied minimal candidates (value 5); boundary accuracy (same 500, deep 500) per winner: {(500, 500): 1}
       {'are': 1, 'can': 1, 'is': 1, 'saw': 1, 'that': -1}  b: {'ALL': 1}
A' H filler: 'the boy that is red'  sum 0  prefixes [0, 0, -1, 0, 0]  Parikh(class) equal to the other: see 04 Lemma I0.3
A' L filler: 'the boy that red can'  sum 0  prefixes [0, 0, -1, -1, 0]  Parikh(class) equal to the other: see 04 Lemma I0.3
```

<!-- file: code/expX_xhat_output.txt -->
```
training depth <= 1: 900 fillers, 32 bigrams, starts ['the'], ends ['boy', 'boys', 'here', 'key', 'keys', 'red', 'saw']
X-hat strings of length <= 11: 4364; not in L(NP) ignoring number: 0; not in L(NP) with number agreement: 168
   agreement counterexample: the boy that are here
   agreement counterexample: the boy that are red
   agreement counterexample: the boys that is here
   agreement counterexample: the boys that is red
completeness on 2997 random NPs of depth <= 4: missing from X-hat 918
   'the boy that is red': in X-hat True, in L(NP) neutral True, aware True
   'the boy that red can': in X-hat False, in L(NP) neutral False, aware False
   'the keys that is red': in X-hat True, in L(NP) neutral True, aware False
   bigrams of L(NP) seen in 20000 deep NPs: 44; absent from training B: 12  [('here', 'of'), ('here', 'on'), ('here', 'saw'), ('here', 'that'), ('red', 'of'), ('red', 'on'), ('red', 'saw'), ('red', 'that'), ('saw', 'of'), ('saw', 'on')]
training depth <= 2: 900 fillers, 44 bigrams, starts ['the'], ends ['boy', 'boys', 'here', 'key', 'keys', 'red', 'saw']
X-hat strings of length <= 11: 12636; not in L(NP) ignoring number: 0; not in L(NP) with number agreement: 3320
   agreement counterexample: the boy that are here
   agreement counterexample: the boy that are red
   agreement counterexample: the boys that is here
   agreement counterexample: the boys that is red
completeness on 2997 random NPs of depth <= 4: missing from X-hat 0
   'the boy that is red': in X-hat True, in L(NP) neutral True, aware True
   'the boy that red can': in X-hat False, in L(NP) neutral False, aware False
   'the keys that is red': in X-hat True, in L(NP) neutral True, aware False
   bigrams of L(NP) seen in 20000 deep NPs: 44; absent from training B: 0  []
```

<!-- file: code/expX_vp_output.txt -->
```
depth<=1: 300 predicate fillers, 21 bigrams; Y-hat strings len<=11: 22; not in L(VP): 0
depth<=2: 300 predicate fillers, 57 bigrams; Y-hat strings len<=11: 8368; not in L(VP): 5938
   counterexample: think that are here
   counterexample: think that are red
   counterexample: think that can here
   counterexample: think that can red
   counterexample: think that is here
depth<=3: 300 predicate fillers, 66 bigrams; Y-hat strings len<=11: 40190; not in L(VP): 37094
   counterexample: here of the boy
   counterexample: here of the boys
   counterexample: here of the key
   counterexample: here of the keys
   counterexample: here on the boy

-- trigram (k=3) versions
depth<=2 NP: 138 trigrams; strings len<=11: 8924; not in L(NP): 0  []
depth<=2 VP: 152 trigrams; strings len<=11: 3452; not in L(VP): 1812  ['think that the boy saw', 'think that the boys saw', 'think that the key saw']
depth<=3 NP: 148 trigrams; strings len<=11: 12636; not in L(NP): 0  []
depth<=3 VP: 185 trigrams; strings len<=11: 4406; not in L(VP): 2597  ['think that the boy saw', 'think that the boys saw', 'think that the key saw']

-- trigram-local cap two typed counters (relative: N/Pred/saw + that + the ... saw; complement: think that ... Agr)
depth<=2 NP: strings len<=12 passing: 23964; not in L(NP): 0 []; training fillers rejected: 0
depth<=2 VP: strings len<=12 passing: 6296; not in L(VP): 112 ['think that the boy that the boy can see the boy saw', 'think that the boy that the boy can see the boys saw', 'think that the boy that the boy can see the key saw']; training fillers rejected: 0
depth<=3 NP: strings len<=12 passing: 31452; not in L(NP): 0 []; training fillers rejected: 0
depth<=3 VP: strings len<=12 passing: 8289; not in L(VP): 1040 ['think that the boy are red that are here', 'think that the boy are red that are red', 'think that the boy are red that can here']; training fillers rejected: 0
```

<!-- file: code/expB_generalization_output.txt -->
```
depth<=1 C0 seed+0: {'C': 300}  
depth<=1 C0 seed+1: {'C': 300}  
depth<=1 C0 seed+2: {'C': 300}  
depth<=1 C1 seed+0: {'H': 274, 'C': 26}  shared template covers 300/300 training questions
depth<=1 C1 seed+1: {'H': 278, 'C': 22}  shared template covers 300/300 training questions
depth<=1 C1 seed+2: {'C': 20, 'H': 280}  shared template covers 300/300 training questions
depth<=1 C2 seed+0: {'C': 300}  Q-only 2-local+counter
depth<=1 C2 seed+1: {'C': 300}  Q-only 2-local+counter
depth<=1 C2 seed+2: {'C': 300}  Q-only 2-local+counter
depth<=1 C3 seed+0: {'C': 226, 'H': 74}  shared template covers 300/300 training questions
depth<=1 C3 seed+1: {'C': 241, 'H': 59}  shared template covers 300/300 training questions
depth<=1 C3 seed+2: {'C': 240, 'H': 60}  shared template covers 300/300 training questions
depth<=1 C5 seed+0: {'C': 226, 'H': 74}  shared template covers 300/300 training questions
depth<=1 C5 seed+1: {'C': 241, 'H': 59}  shared template covers 300/300 training questions
depth<=1 C5 seed+2: {'C': 240, 'H': 60}  shared template covers 300/300 training questions
depth<=1 C6 seed+0: {'H': 211, 'C': 89}  shared template covers 300/300 training questions
depth<=1 C6 seed+1: {'C': 82, 'H': 218}  shared template covers 300/300 training questions
depth<=1 C6 seed+2: {'C': 84, 'H': 216}  shared template covers 300/300 training questions
depth<=2 C0 seed+0: {'C': 172, 'H': 128}  
depth<=2 C0 seed+1: {'C': 177, 'H': 123}  
depth<=2 C0 seed+2: {'C': 176, 'H': 124}  
depth<=2 C1 seed+0: {'H': 300}  shared template covers 300/300 training questions
depth<=2 C1 seed+1: {'H': 300}  shared template covers 300/300 training questions
depth<=2 C1 seed+2: {'H': 300}  shared template covers 300/300 training questions
depth<=2 C2 seed+0: {'C': 300}  Q-only 2-local+counter
depth<=2 C2 seed+1: {'C': 300}  Q-only 2-local+counter
depth<=2 C2 seed+2: {'C': 300}  Q-only 2-local+counter
depth<=2 C3 seed+0: {'H': 266, 'C': 34}  shared template covers 296/300 training questions
depth<=2 C3 seed+1: {'H': 271, 'C': 29}  shared template covers 297/300 training questions
depth<=2 C3 seed+2: {'H': 270, 'C': 30}  shared template covers 298/300 training questions
depth<=2 C5 seed+0: {'H': 266, 'C': 34}  shared template covers 296/300 training questions
depth<=2 C5 seed+1: {'H': 271, 'C': 29}  shared template covers 297/300 training questions
depth<=2 C5 seed+2: {'H': 270, 'C': 30}  shared template covers 298/300 training questions
depth<=2 C6 seed+0: {'H': 266, 'C': 34}  shared template covers 296/300 training questions
depth<=2 C6 seed+1: {'H': 271, 'C': 29}  shared template covers 297/300 training questions
depth<=2 C6 seed+2: {'H': 270, 'C': 30}  shared template covers 298/300 training questions
C7 base lexicon: 10 tied S5 winners; C3 outcome per winner: {"{'C': 300}": 4, "{'H': 266, 'C': 34}": 6}
C7 enlarged lexicon: 13 tied S5 winners; C3 outcome per winner: {"{'C': 300}": 7, "{'H': 195, 'C': 105}": 6}
```

<!-- file: code/corpus_r5_baseline_output.txt -->
```
items 111776 (complex subjects 601)
FIRST-finite: 107687/111776 = 0.963; complex subjects 402/601 = 0.669
counter (W_role): 105385/111776 = 0.943; complex subjects 461/601 = 0.767
items where the two rules differ: 5589; counter right in 1475
counter failures starting with a subordinator (fragment-type): 3280/6391
```
