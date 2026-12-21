# 形式的・体系的な記述への改訂（2026-12-20）

- 出発点：ChatGPT の提案「論文13：形式的・体系的な記述への改訂提案」（2026-12-20、基準版 `72b53d8`）。
- 作業：Claude（Opus 5.5）が提案を原稿と照合して査読し、採否を決めて英日両版に反映した。
- **数学の主張は変えていない。** 番号つきの定理・補題・命題・系の本文は英日とも一字一句同じ（スクリプトで照合）。定義「Evidence」は番号なしから番号つきに変えただけで本文は同一。
- 変わったのは、§2 の定義の立て方、§2 の小節構成、節・小節の見出し、序論の重複、それに伴う §2 の番号である。

## 1. ChatGPT の提案の査読

### 1.1 正しかった診断

| 項目 | 確認結果 |
|---|---|
| 序論の語数（論文13 約3,240語、TCS #1 約820語） | 同じ数え方で 3,240 / 820。正確 |
| 序論と §2 の重複 | 正しい。$d$ 穴文脈、$\mathrm{Sub}_d(s)$、過渡冪等元とファイバーが序論と §2 の両方で定義されていた。§1.4 の鳩の巣の彩色は定理3.5 の証明と重複。「定理2.6 は $t=s$ の場合」という一文が §1.6・§2.3・§2.4 の三か所にあった |
| 二元半束 $\mathsf U_1$ の二つの型付けを Example にする | 有効。この対比は §1.3 の物語と §2.3 の段落（「In Section 1 the unmarked value 1 …」）に分散しており、参照できる対象になっていなかった |
| 不変条件（主張・量化順序・尺度の区別・Lean 対応の維持） | 妥当。そのまま採用 |

### 1.2 誤り・不正確な点

1. **見出し表の対象が混在している。** 表の上三行（The price of a typing at one hole / Commuting fibres … / Observation by tests）は序論の小節 §1.3–1.5 で、本文の節ではない。それらに「Quantitative One-Hole Substitutability」などの技術的な名前を付けると、提案自身の改訂案C（技術的詳細を序論から出す）と逆行する。一方、本文の §3（Counting words up to substitution）、§4（From bounded languages to short completions）、§5（One hole: descent on the image size）は表から漏れていた。
2. **見出しの大文字化。** TCS #1 は Title Case だが、論文13 は全体が sentence case で統一されている。混ぜないほうがよい。
3. **定義2.2（Good MCFGs）の分割は費用に見合わない。** 定義2.2 は一つのまとまった概念（良い MCFG とその表示）で、長すぎるわけではない。分割すると番号が増えるだけで読みやすさはほとんど変わらない。本当に欠けていたのは逆で、**中心概念の $\mathrm{Sub}_d(s)$、$\mathrm F_t$、Evidence、$\mathrm F_{\mathcal C}$ が番号つきの定義になっていなかった**こと（Evidence は番号なし、他は地の文）。
4. **証拠量の共通記法は導入しない。** 提案自身が注意するとおり、(b)(c) は「作用素・学習者が存在して、各文法について…」という量化で、(a)(d) とは形が違う。$\mathrm{cost}_X(G)$ のような共通記法はこの違いを隠す。定理2.6 の四項目が既にそれぞれの量化を正しく書いているので、尺度を番号つき定義に入れて参照可能にすれば足りる。
5. **見落とし。** 局所群の段落（全文字割当てでの言い換え）が「Reading the condition from the tests」の下にあったが、内容は検査ではなく $\mathrm F_s$ と定理2.6 についてである。また、例3.4（検査の向き）が同じ $\mathsf U_1$ を使う対比であることに提案は触れていない。

### 1.3 採否のまとめ

| 提案 | 判断 |
|---|---|
| A：§2 の定義体系の再設計 | 採用（形を変えて）。中心概念を番号つき定義にし、定義2.2 は分割しない |
| A：証拠量の共通記法 | 不採用（上の4） |
| B：見出しを数学的対象の名前に | 採用。ただし本文の節を対象にし、sentence case を保つ。序論の小節は説明的な名前を残しつつ短くした |
| C：序論と本文の役割分離 | 採用。ただし圧縮は控えめ（下の3.3） |
| D：$\mathsf U_1$ の対比を Example に | 採用（例2.10）。例3.4 への参照を加えた |
| E：証明構造の可視化 | 採用。§2.6 に三つの道筋を箇条書きで置き、序論の「Proof ideas」から節ごとの道案内を外した |

## 2. 反映した改訂

### 2.1 §2 の構成（旧 → 新）

| 旧 | 新 |
|---|---|
| §2 Definitions and the two theorems | §2 Preliminaries and main theorems |
| §2.1 Contexts and the promise（地の文で定義） | §2.1 Contexts and typed substitutability：**定義2.1**（$d$ 穴文脈、分布、$\equiv_{L,s}$、$\mathrm{Sub}_d(s)$、$\mathcal S_{\bar d}(s)$、約束）、補題2.2 |
| §2.2 Presentations and measures | §2.2 Grammars and measures（内容は不変） |
| （§2.3 の地の文で $K_t$、過渡的、$\mathrm F_t$） | §2.3 Transient idempotents：**定義2.7**（$K_t$、過渡的、冪等元の順序、ファイバー、$\mathrm F_t$） |
| §2.3 Evidence（番号なし定義） | §2.4 Evidence：**定義2.8**、定理2.9、**例2.10**（一つの半束、二つの型付け）、「All letter assignments」の段落（局所群、旧 §2.4 から移動） |
| §2.4 Independent observation（地の文で定義） | §2.5 Independent observation：**定義2.11**（パターン、充足語、露出、$I$、$\mathrm F_{\mathcal C}$）、定理2.12、命題2.13、定理2.14、系2.15 |
| §2.5 The modules of the proof | §2.6 Proof structure：三つの道筋の箇条書き＋部品表 |

冪等元の順序 $e'\le e$ は、露出の定義（旧 §2.4）から定義2.7 に移した。§3 の補題3.2 がこの順序を使うため、先に定義するほうが依存順に合う。

### 2.2 本文の見出し（英／日）

| 節 | 旧 | 新 |
|---|---|---|
| §3 | Counting words up to substitution／代入のもとで語を数える | Substitution classes of words／語の代入類 |
| §3.1 | One hole leaves every word distinct | One hole: transient values and the ideal $I$ |
| §3.2 | Two holes force a common bounded language | Two holes: uniform reduction to a bounded language |
| §4 | From bounded languages to short completions | Short completions with two or more holes |
| §4.1 | Two or more holes: the lengths of one subtree | The lengths of one subtree |
| §5 | One hole: descent on the image size | Short completions with one hole |
| §5.3 | Cutting a slot into powers and short words | Periodic decomposition of a slot |
| §6 | How a noncommuting pair forces a long sentence | Exponential lower bounds at one hole |
| §6.1–6.3 | Where two trees differ / Keeping the same replacements … / The missing type | Substitutable source languages / Encoding over the given alphabet / Deleting one type |
| §7 | From completions to learning | Characteristic samples and identification |
| §7.1, 7.3–7.5 | Two examples for a rule / The word operators and the original thickness / Enlarging the data / Forcing and learning on texts | Rule tests in a sorted signature / Word operators and CFG thickness / Enlarged data at two holes / Forcing sets and locking sequences |
| 序論 §1.3–1.5 | The price of a typing at one hole / Commuting fibres set the price, and a second hole removes it / Observation by tests | Two typings of one semilattice / Commuting fibres and the second hole / Regular tests |

§4 は一穴と共通の準備（補題4.1・4.2）も含むが、節の冒頭がそれを述べているので見出しは主題の二穴に合わせた。

### 2.3 序論

- 定義の再掲には §2 の定義番号を付け、定義の役割を §2 に移した（定義2.1・2.7・2.8・2.11）。
- §1.4：鳩の巣の彩色の詳細（色の数と $c_s$ の式）を削り、定理3.5 の証明を指した。CY16 の引用以降の段落を圧縮した（12月19日の改稿記録が次の候補として挙げていた箇所）。$\bar d\ge2$ を扱う二つの理由と fan-out についての主張は残した。
- §1.3：$s_1$ の段落の重複文を一つ削除し、例2.10 への参照を付けた。
- 主結果B：「定理2.6 は $t=s$ の場合…」の一文を削除（§2.4 に残る）。
- Proof ideas：節ごとの道案内を §2.6 に移し、考え方だけの短い段落にした。

### 2.4 量

| | 改訂前 | 改訂後 |
|---|---|---|
| 英語版 序論（TeX 語数） | 3,240 | 3,075（−5%） |
| 英語版 §2（TeX 語数） | 3,985 | 4,324 |
| 日本語版 序論（文字数） | 27,171 | 26,134（−4%） |
| 英語版 頁数 | 33 | 34 |
| 日本語版 頁数 | 32 | 32 |

序論の圧縮は提案の目安（2〜3割）より小さい。12月19日の改稿で TCS #1 の査読者の観点から加えた内容（de la Higuera との違い、型付けがクラスのパラメータであること、$\bar d\ge2$ を扱う理由、$L^*$ の例）は、序論でしか果たせない役割なので削らなかった。今回の効果は語数ではなく、定義・例・命題の置き場所が一つに決まったことにある。

## 3. 番号の対応

§3 以降の番号は変わらない。§2 だけが変わる。

| 旧 | 新 | ラベル |
|---|---|---|
| — | 定義2.1 | `def:sub`（新設） |
| 補題2.1 | 補題2.2 | `lem:onecontext` |
| 定義2.2 | 定義2.3 | `def:mcfg` |
| 定義2.3 | 定義2.4 | `def:measures` |
| 補題2.4 | 補題2.5 | `lem:geometry` |
| 補題2.5 | 補題2.6 | `lem:nonadjacent` |
| — | 定義2.7 | `def:transient`（新設） |
| 定義（番号なし） | 定義2.8 | `def:evidence` |
| 定理2.6 | 定理2.9 | `th:main` |
| — | 例2.10 | `ex:twotypings`（新設） |
| — | 定義2.11 | `def:tests`（新設） |
| 定理2.7 | 定理2.12 | `th:completion` |
| 命題2.8 | 命題2.13 | `prop:sharper` |
| 定理2.9 | 定理2.14 | `th:pair` |
| 系2.10 | 系2.15 | `cor:intrinsic` |
| §2.3 / §2.4 / §2.5 | §2.4 / §2.5 / §2.6 | `sec:evidence`（新ラベル）/ `sec:observation` / `sec:roadmap` |

Lean：番号つきの数学的主張の本文は変わっていないので、`formalization/COVERAGE_DEC19.md` の証人はそのまま対応する（番号だけ読み替える）。新設の定義2.1・2.7・2.11 は既存の地の文の定義を囲んだもので、新しい主張ではない。新設の例2.10 は §1.3 と補題6.4 で既に述べていた事実をまとめたもので、Lean の個別の証人はまだない。Lean は今回再実行していない。

## 4. 検査

- 英語版 pdfLaTeX、日本語版 XeLaTeX ともビルド成功（未定義参照なし）。
- `checks/` の7つの検査はすべて記録と一致。ただし `replay.txt` の `label` は 75 → 82（新ラベル7個：`def:sub`、`sec:transient`、`def:transient`、`sec:evidence`、`def:evidence`、`ex:twotypings`、`def:tests`）。独立数式の英日一致は 60 のまま。
- 定理・補題・命題・系の本文を改訂前と比較し、英日とも差分なし。

## 5. 見送ったもの・次の候補

- 例2.10 の表は、版組によっては例の本文と別の頁に分かれる（現在の英語版では 10–11 頁）。投稿用の版組で確認する。
- 序論をさらに短くするなら、§1.5 の第一段落（分布の代表と正則制約の関係）を §2.5 の定義2.11 の直後に移す案がある。序論の問いの動機を弱めるので今回は見送った。
- 提案の「Lemmas 4.4、5.3–5.6 の前に局所的な仮定・記法をまとめる」は、証明の読みやすさに直接関わるので、著者が §1–2 の新しい形式を評価した後に行うのがよい（提案の手順3と同じ順序）。

## 追補：補題（Geometry and short witnesses）(a) の明示化（2026-12-20）

- 主張 (a)「節点は互いに素な \(d_A\) 個の区間を成分ごとに成分の順に占め、隣り合う区間の間に少なくとも一つの位置がある」を、位置の添字で書き直した（英日）。\(w=a_1\cdots a_n\)、節点の産出 \((u_1,\ldots,u_{d_A})\) に対し、\(i_k\le j_k\)、\(u_k=a_{i_k}\cdots a_{j_k}\)、\(j_k+1<i_{k+1}\)。隣り合う成分の間の空でない語を明示し、内側の空白が空でない \(d_A\)-文脈 \(E\) で \(w=E[u_1,\ldots,u_{d_A}]\) となることと同値であると添えた。証明は不変。

## 追補：良い MCFG の定義の明示化（2026-12-21）

- 定義の直前の導入文の後に、良い規則が禁じるものを (i)–(iv) として一段落で例示した（英日）。(i) 空の成分（\(\rho_j\in(\Sigma\cup\mathrm{Var}(\rho))^+\)）、(ii) 子の成分の複写・削除（(G1)）、(iii) 順序の入れ替え（(G2)）、(iv) 一つの成分の中での隣接（(G3)）。成分の境目で並ぶ \(A\to(x_{1,1},x_{1,2})(B)\) は許されることと、Yoshinaka (2011, p. 1824) の λ-free・non-erasing・non-permuting・non-merging との対応を添えた。
- 定義 (G1)–(G3) に名前（線形性・順序・非隣接）と一言の意図をつけ、(G1)(G2) はつなげた列、(G3) は各成分についての条件であることと、(G3) は境目をまたぐ並びを禁じないことを明記した。変数 \(x_{i,j}\) の意味と成分が空でないことも定義中に書いた。
- 定義の後の段落に、(G3) を木のすべての規則に当てはめると各節点の隣り合う成分が空でない語で隔てられる（補題 Geometry (a)）ことを一文加えた。条件の中身・番号・ラベルは不変。
- 補題 Geometry (a) の証明を「区間」と「隙間」の二文に書き直した（英日）。隙間は、隣り合う二成分を初めて同じ成分 \(\rho_m\) の中に置く祖先の規則を指定し、そこでの (G3)（\(c'=c+1\) の場合）または間の成分 \(x_{C,c+1}\)（\(c'>c+1\) の場合）で示す。旧版の「親の隙間を受け継ぐ」の場合分けと、暗黙だった \(c'>c+1\) の場合を明示化した。
- 補題 Geometry (b) の証明を「加法性・下界・上界」の三段に書き直した（英日）。他の節から参照されていない正確な式 \(\min_{w\in W_\pi}|w|=\mu(S_0)+\operatorname{dist}(S_0,A)+\delta(\pi)\) と重みつき依存グラフを外し、上界は、道上で左辺が重なる部分木の切り詰めと、道の外を最短の木に置き換える操作で得た木の長さ \(\le\sum_j\mu(\pi_j)\le|G|(1+\tau)\) として示した。\(\delta(\pi)\) を「超過」と名付けた（§4 の参照名）。§4・§7 が使う \(\delta(\pi)\le\mu(\pi)\le\tau_{\mathrm{rule}}\) は下界の段にそのまま残る。
- 補題 Geometry を TCS #1 の R1 の観点で整えた（英日、2026-12-21）。(1) 証明の中でしか定義されていなかった \(\mu(A)\)・\(a_\pi\)・\(\mu(\pi)\)・\(\delta(\pi)\) を定義2.4（Size and thickness）へ移した。§4・§7 がこれらを参照しているため（R1.21 型）。\(\tau=\max_A\mu(A)\) と書き、表 Grammar measures に一行加えた。(2) (b) の主張を記号で「\(\delta(\pi)\ge0\)、\(a_\pi\le\mu(\pi)\le\tau_{\mathrm{rule}}\)」とし、「(G3) を使わない」を「(G1) だけを使う」とした。(3) (b) の証明で \(\pi(v)\) と「最短の木」（産出の長さが \(\mu(B)\) の木）を明示した。(4) (c) の証明を、\(E_{S_0}=\hole\) の場合を先に分け、道の外を固定すると道上の規則が固定した \(d_A\)-文脈を埋める写像になること（(G1)(G2)）、(a) から内側の空白が空でなく \(|E_A|_0=|w|-|\uu u|\le\tau_{\mathrm{rule}}\) であること、部分木の差し替えで \(E_A[\uu u']\in L(G)\) となることを順に書いた。主張の数学的内容と番号は不変。
- 著者の改稿（`f288093`、補題 Geometry の証明の簡潔化と短い表示式のインライン化）への微修正（英日、2026-12-21）。(c) の証明に「(a) により内側の空白は空でないので \(E_A\) は \(d_A\)-文脈である」を加えた。§5 の \(\rho_L(A)=\min\{d>0:A\equiv A^{1+d}\}\) は §5 を通して使う量の定義なので表示に戻した（独立数式 46 → 47、`checks/replay.txt` を更新）。序論の約束 \(\mathcal S_{\holes}(s)\) は §2 に正式な定義があるのでインラインのままとした。
- 補題 Geometry (b) の下界の段落を二文に縮めた（英日、2026-12-21）。中身は \(\mu(\pi)\le\min_{W_\pi}|w|\le\tau_{\mathrm{rule}}\)（§4・§7 が使う）だけで、\(\mu(A)\le\mu(\pi)\) は最短の子に \(\pi\) を当てること、\(a_\pi\le\mu(\pi)\) は定義、\(\tau\le\tau_{\mathrm{rule}}\) は \(A\) の規則に当てることから一言で出る。上界の段落は不変。
- 補題 Geometry (b) の上界 \(\sum_{\sigma\in P}\mu(\sigma)\le|G|(1+\tau)\) の根拠を本文で明示した（英日、2026-12-21）。各規則を \(|G|\) への寄与 \(s_\sigma=1+k_\sigma+|\rho_1\cdots\rho_{d_A}|\) で重み付けし、\(\sum_\sigma s_\sigma\le|G|\) と \(\mu(\sigma)\le a_\sigma+k_\sigma\tau\le s_\sigma(1+\tau)\) を書いた。脚注で、\(|P|\le|G|\) は正しいが \(\mu(\sigma)\le1+\tau\) は一般に成り立たないこと（例：\(S\to\mathrm a\)、\(S\to\mathrm{aaaaa}\) で \(\tau=1\)、\(\mu(S\to\mathrm{aaaaa})=5\)）を示した。
- \(|E|_0\) に言葉を添えた（英日、2026-12-21）。型付き代入可能性の定義 (a) で「文脈 \(E\) に含まれる文字の個数（穴は数えない）」、補題 Geometry (c) の主張で「含まれる文字の個数が \(|E_A|_0\le\tau_{\mathrm{rule}}\)」とした（英語版は (c) の文の作りも整えた）。
- §2.2 の段落「尺度（Measures）」を削除した（英日、2026-12-21）。内容は §1.2（\(\tau\le\tau_{\mathrm{rule}}\le|G|(1+\tau)\) で分類は尺度によらない）、§1.3 の \(X_n\)、先行研究の段落（de la Higuera 1997）、定理の主張、定義2.4 と重複していた。ここにしかなかった二点（\(|G|\) と \(\tau\) が TCS #1・[Y11, §4.3] の記号と同じであること、表 Grammar measures への案内）は定義2.4 の直後の文に移した。
- 補題「非隣接は正規形」の証明を、構成は Yoshinaka [Y11, Lemma 1] の引用とし、本稿の評価（サイズ \(2^{f-1}|G|\)、\(\tau\) の不変性、厚みは補題 Geometry (b)）だけを示す形に縮めた（英日、2026-12-21）。Y11 はサイズを \(p,r\) 定数で \(O(\|G\|)\) と述べるだけで、\(\tau\) と厚みは扱っていないため、評価は本稿に残す。旧版の完全な証明（規則の作り直しと木の帰納法）はこのコミットの前の版にある。主張は不変。
- 「イデアル」に言葉を添えた（英日、2026-12-21）。定義（過渡冪等元と可換なファイバー）(a) で両側イデアルを「左右どちらから何を掛けても出ない空でない部分集合」と定義し、最小イデアル \(K_t\)、因子を含む語の値も \(K_t\) に入ること、例（\(\mathsf U_1\) では \(K_t=\{\zeta\}\)、群では \(K_t=\T\)）を書いた。それより前の §1.4 と要旨には括弧書きで説明を入れた（英語の要旨は 250 語）。
- 著者の判断で、要旨の「最小イデアル」の括弧書きは外した（英日、2026-12-21）。§1.4 と定義の説明は残す。
- 最小イデアルの記号を \(K_t\) から \(J_{\mathsf T}\) に改めた（英日、2026-12-21）。\(K_t\) は \(t\) に依存するように見えるが、実際には半群 \(\mathsf T\) だけで決まるため。記号はマクロ `\minideal`（`main.tex` と `japanese/main_JP.tex` の冒頭で一度だけ定義）で書き、後で一括で変えられるようにした。§5 の証明内で変換の像を表していた局所的な \(J\) は \(Q\) に替えた（4か所ずつ）。定義 (a) の存在の一文を「\(\mathsf T\) 自身がイデアル、\(x\in I\)、\(y\in I'\) なら \(xy\in I\cap I'\)、有限なので全イデアルの共通部分が最小イデアル」と書き直した。`formalization/COVERAGE_DEC19.md` に記号の変更を記録した。
- 過渡冪等元の定義の後の段落で、原始的な語と原始根を例つきで定義し、「二つの正の語が可換 ⇔ 原始根が一致」を直接述べた（英日、2026-12-21）。巡回移動による説明は外した。引用は BPR の §1.3・7頁とした（旧版の「命題 1.3.1、1.3.3」は巡回移動の主張の出典で、新しい二つの事実に同じ番号が当たるかは原典で未確認のため）。
- 定義（過渡冪等元と可換なファイバー）(a) を TCS #1 の R1 の観点で整理した（英日、2026-12-21）。(a) は両側イデアル・最小イデアル（全両側イデアルの共通部分）・過渡的な値の定義だけにし、存在の根拠、帰結 \(t(u)\in J_{\mathsf T}\Rightarrow t(w)\in J_{\mathsf T}\)（\(u\) が \(w\) の因子）、群の例を定義直後の段落に移した。\(\mathsf U_1\) の例は例2.10 を参照する形にした（重複を避けるため）。
- 定義2.8（証拠）を (a)–(f) の項目に分けて形式的に書き直した（英日、2026-12-21）。記号（\(L(G)\)、列の連結 \(\sigma\tau\)、空列 \(()\)、接頭列 \(\sigma_n\)）を先に定め、同定の量化（\(n_0\) と \(n\ge n_0\)）、意味的固定列の条件 \(L(\mathcal A(\sigma\tau))=L\)（\(\tau=()\) を含む）、集合と列の費用を式で書いた。意味的固定列は「\(L\) と学習者 \(\mathcal A\) の」と学習者を明示し、文法は変わってよく言語だけが固定されることを添えた。定義の直後に、最後に現れた順に規則を並べる学習者と \(L=\{\mathrm a,\mathrm b\}\) の例（\((\mathrm a,\mathrm b)\) は固定列、\((\mathrm a)\) は固定列でない）を置いた。番号は不変。独立数式 47 → 48。
- 定義2.8 の後の意味的固定列の例を、Clark–Eyraud の学習者と代入可能な \(L=\{\mathrm a^n\mathrm c\mathrm b^n:n\ge0\}\) の例に差し替えた（英日、2026-12-21）。\((\mathrm c,\mathrm{acb})\)（費用6）は固定列で、標本が増えて文法が大きくなっても言語は \(L\) のまま。\((\mathrm c)\) は固定列でない。\(\{\mathrm c,\mathrm{acb}\}\) からの文法を実際に構成し、長さ9まで \(\mathrm a^n\mathrm c\mathrm b^n\) を生成することを確かめた。
- 定義2.8 の後の例を四段落に広げた（英日、2026-12-21）。(1) Clark–Eyraud の学習者で \((\mathrm c,\mathrm{acb})\) が意味的固定列であること、(2) 一語だけでは消去律により類が合わさらず固定列にならないので、費用6が最小であること、(3) 集合だけで決まる学習者では固定列と特性標本が一致し、最初の語を無視する学習者では一致しないこと（\((\mathrm c,\mathrm{acb})\) は固定列でなく \((\mathrm{acb},\mathrm c,\mathrm{acb})\) は固定列）、(4) 定理2.9 の問いと \(W_n\) へのつながり。計算で、一語の標本はその語しか生成しないこと、\(\{\mathrm c,\mathrm{acb}\}\) を含む部分集合が長さ11まで \(L\) を生成すること、\(\mathrm a^4\mathrm c\mathrm b^4\) までの語の固定集合で費用最小が6であることを確かめた。最初の語を無視する学習者が \(L\) を同定するかは全テキストで確かめていないので書いていない。
- 「証拠量の測り方」段落の冒頭に、意味的固定列を使う理由を二文で加えた（英日、2026-12-21）。特性標本は作用素を前提とするが、固定列はどの学習者でも定義でき、同定する学習者は必ずもつ（BB75）。従って学習方式によらない尺度であり、定理2.9の下界はすべての学習者に及ぶ。存在定理は証明には使わず、尺度の意味づけとしてのみ引く。未対応の注意：定義2.8(c) の同定は文法自体の収束を要求するため、例の Clark–Eyraud 学習者（文法が増え続ける）は (c) の意味では同定しない。
- 同定の定義を TCS#1（01_fixed-h-cfg §2.3、Gold の説明的モデル：文法そのものの安定）に合わせた（英日、2026-12-21）。定義2.8(c) は既にこの形なので変更なし。食い違っていたのは例のほうで、語を読むたびに Clark–Eyraud の構成 \(\widehat G_K\) を計算し直す学習者は文法が止まらない（\(\mathrm a^n\) ごとに別の類ができる。TCS#1 §5 の \(L_{\mathrm c}\) の注意と同じ問題）。例の学習者を TCS#1 と同じ保守的な学習者（CE の SGL）に替え、(c, acb) の後は文法そのものが変わらないこと、\(\mathcal A\) が \(L\) を同定することを書いた。最小費用の段落と順序依存の段落もこれに合わせた（集合駆動の学習者の出力は \(\widehat H_K\) に改名）。計算で、\(\{\mathrm a^n\mathrm c\mathrm b^n:n\le m\}\) の類の数が \(m=1,\dots,5\) で 5,9,13,17,21 と増えること、保守的学習者が (c,acb) と (c,acb,aaacbbb,acb) の後に L を生成し、(acb,acb) の後は {acb} のみであることを確かめた。n≤4 の語3つまでの列では、保守的学習者の固定性は順序に依存しなかったので、順序依存の例は「先頭の一語を捨てる学習者」のまま残した。
