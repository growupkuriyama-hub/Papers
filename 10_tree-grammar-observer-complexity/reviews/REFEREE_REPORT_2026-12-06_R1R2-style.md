# 査読報告：論文10「Polynomial and Exponential Witness Bounds for Tree Grammars under Finite-Algebra Typing」

- 対象：`10_tree-grammar-observer-complexity/main.tex`（main `0bb92ff`、pdfLaTeX で 20 頁、警告なし）
- 査読者：Claude（Opus 5.5）、2026-12-06
- 方針：TCS #1（TCS-D-26-00494）の Reviewer 1（R1.1–R1.37）と Reviewer 2（R2.1–R2.11）が実際に指摘した**型**を一つずつ本稿に当てはめ、さらに全証明を手で追い、数値主張を独立に再計算した。番号は本稿の PDF 番号（Definition 2.1 … Theorem 5.12）。
- 日本語版 `japanese/main_JP.tex` と Lean 形式化（`formalization/`）の中身は査読対象外（Lean については §3 M8 で言及のみ）。

---

## 0. 総合判定

**Major revision（数学的内容はおおむね正しい／位置づけと提示に大きな改稿が必要）**

全証明を追った範囲で、主定理（Thm 3.6, 3.10, 3.13, 3.14, 3.17, Cor 3.15, 3.18, Thm 3.20, 4.2, 4.4, Lemma 5.1, 5.2, Thm 5.5, 5.12）に**致命的な誤りは見つからなかった**。数値主張（Prop 3.1, 3.8, 例 3.19、AND の具体対、Σ3 の 19,683 分類、4 元 quasigroup の 576/384）もすべて再現した（§6）。

一方、TCS #1 の R1 が「the main result is an elegant generalization of ... the only serious error is ...」と書いた型の指摘が、本稿では**先行研究の欠落**として現れる。最大の問題は次の一点である。

> **本稿のクラス $\mathcal C_h^{\mathrm{reg}}$ は、Fernau (2007, RAIRO ITA 41:351–374) の δ-distinguishable 正規木言語（δ = h）と一致する。** 参考文献には Fernau2007 があるのに、本文では一度も引用していない。

この点を正しく位置づければ、本稿の新規性は「定性的な学習可能性」ではなく「**展開木サイズの量的上界・下界と、その代数的境界**」に限られる。それは十分に TCS 水準の貢献になり得る。ただし現状の書き方では、R1/R2 の言う「既存の枠組みの言い換え」と判断される危険が高い。

---

## 1. 論文の要約（査読者の理解）

固定された有限 Σ-代数への準同型 $h$（observer）で型付けされた代入可能性 $\mathcal C_h$ の正規木言語を、正例から学習する。通常の厚さ $\theta$ と型別厚さ $\tau$ を区別し、次を示す。

1. 上界：線形群 observer（Thm 3.6）、キャンセル数・順位・層別・合同（Thm 3.10–3.13）、逐次アーベル層と消約層（Thm 3.14, 3.17, Cor 3.15, 3.18）。
2. 特徴標本への移送（Thm 4.4）。
3. 下界：連言文脈があれば、θ が線形で ‖G‖ も線形な標的に対して、全集合駆動作用素の特徴標本と全学習者のロッキング列に $2^n$ ノードの木が要る（Thm 5.5）。
4. 分類：全射 2 元（affine ⇔ P, Cor 5.7）、Σ3 の 19,683 表（Thm 5.10、計算機援用）、全元命名の半群（local group ⇔ P, Thm 5.12）。

---

## 2. 編集者向けの要旨（E.1 型）

| 観点 | 評価 |
|---|---|
| 正しさ | 高い。修正が必要なのは主張の言い過ぎ 1 件（Prop 3.8 の解釈）と記述の誤り数件のみ。 |
| 新規性 | **要再構成**。定性的部分は Fernau 2007 と一致し、下界の論法は Angluin 1980 の tell-tale の定型。新規なのは量的部分と代数的分類。著者自身の #1・#2 との関係も本文で整理されていない。 |
| 提示 | **要大改稿**。記号の多重使用（ρ が 5 通り、S・K が 4 通りなど）、前方参照、証明局所の用語が多い。TCS #1 の R1.2・R1.8・R2.4 と同じ型。 |
| 再現性 | 良好。Σ3 の検証器は 2 秒で再現した。Σ3 以外の計算主張（4 元 quasigroup）には証明書がない。 |

---

## 3. 主要指摘（Major）

### M1. Fernau (2007) の欠落：クラスと学習器はすでに知られている〔R1.1, R1.3, R2.1 型〕

Fernau (2007, §3 Def. 3.1, Thm 4.5) は、決定性木オートマトンの遷移として与えられる distinguishing function δ について δ-distinguishable 正規木言語を定義した。Thm 4.5(3) には「$u\#t_1, v\#t_1\in T$ かつ $\delta(t_1)=\delta(t_2)$ ならば $u\#t_2\in T \iff v\#t_2\in T$」という特徴付けがある。

査読者の確認：この条件は本稿の Definition 2.1 と同値である。
- (3) ⇒ h-代入可能：$t_1,t_2$ が同型で共通文脈 $c$ を持つとき、任意の $u\in\D(t_1)$ について $\{c,u\}$ が $t_1$ を受理するので、$c\in\D(t_2)$ から $u\in\D(t_2)$ が出る。
- 逆：$u,v\in\D(t_1)$ かつ $u\in\D(t_2)$ なら、$t_1,t_2$ は $u$ を共有するので $\D(t_1)=\D(t_2)\ni v$。

したがって、δ = h（有限 Σ-代数は全域な決定性遷移そのもの）のとき $\mathcal C_h^{\mathrm{reg}}$ = δ-DT である。さらに次の対応もある。
- Fernau の δ-Ident（併合アルゴリズム、多項式更新時間、union–find）↔ 本稿の $\B_h$ と Prop 4.3。
- Fernau の telltale 集合 χ(T,δ)（Thm 5.1、状態ごと 1 個、遷移ごと 1 個の最小木）↔ 本稿の $K(G,h)$。
- Fernau は χ の**大きさの上界を与えていない**。この空白こそ本稿の Thm 4.4 と §3 の上界が埋めるもので、本稿の存在意義になる。

**要求**
1. 導入と §2 で Fernau 2003（TCS 290:1679–1711）と Fernau 2007 を引用する。$\mathcal C_h^{\mathrm{reg}}$ = δ-DT（δ = h）を命題として明示し、上の 2 行の証明を付ける。
2. Contributions を、定性的な同定可能性・多項式更新時間は既知（Fernau、Yoshinaka 2015）で、新規は「展開ノード数の量的上界・下界と、その代数的境界」だと書き直す。TCS #1 の R1.1 への回答と同じ構図にする。
3. §6 冒頭の Related work（Kasprzik–Yoshinaka、Yoshinaka 2015、CKKY）に並べて、Fernau との差（サイズ評価の有無）を 1 段落で述べる。
4. Knuutila–Steinby (1994, TCS 129:337–367) の代数的な木言語推論も関連研究として挙げる。

なお Remark 5.3 は 0-可逆性との関係を Sakakibara・López らで説明しているが、Fernau 2007 Example 3.2 は自明な δ で 0-reversible 木オートマトンを（わずかに一般化して）回収している。ここも Fernau に寄せて書くのが自然である。

### M2. 「多項式」の意味と、上界・下界の非対称〔R1.1, R1.24, R2.3 型〕

(a) **θ 相対の多項式。** 性質 P は「$\nrm G$ と $\theta(G)$ の多項式」である。RTG では $\theta$ 自体が $\nrm G$ の指数になり得る（例：$A_i\to f(A_{i-1},A_{i-1})$ のみ）。したがって P 側は de la Higuera (1997) の意味の多項式特徴集合ではない。Clark–Eyraud 以来の thickness 規約だが、TCS #1 の R1.1 回答で Eyraud–Heinz–Yoshinaka (2016) の基準を区別したのと同様に、§2 で明示すべきである。逆に E 側は θ も ‖G‖ も線形なので、こちらは θ 規約に依存しない本物の分離である。この強さを強調すると論文が締まる。

(b) **上界は $\B_h$ の特徴標本のみ、下界はロッキング列も含む。** Remark 4.6 の保守的学習器について、ロッキング列の大きさに多項式上界は出ない。$K$ を提示し終えた時点で $L(H)\ne L$ なら、再構成を起こすために $L\setminus L(H)$ の要素が必要で、その大きさは制御できない（TCS #1 で EHY2016 Appendix を引いて認めた「遅延」の問題と同型）。それにもかかわらず Cor 5.7・Thm 5.12 の「Equivalently ...」の文は、どの学習モデルで同値なのかが読み取りにくい。次のように書き分けるべきである。
- 多項式側：集合駆動作用素 $\B_h$ の特徴標本。
- 指数側：特徴標本を持つ全集合駆動作用素と、TxtEx 学習者の全ロッキング列。
- ロッキング列の多項式上界は主張しない（あるいは未解決と明記する）。

(c) Remark 4.6 は収束証明を含むので、**Proposition に格上げ**する。保守的学習器の更新時間（新データの所属判定 $O(\size t\cdot P)$ を含む）も述べる。TCS #1 の R1.24/R1.25 で問題になった箇所なので、ここは手厚くしておく価値がある。

### M3. 下界の論法の出典と、本稿の本当の新しさ〔R1.1, R1.22, R2.1 型〕

Lemma 5.1（single-tree exclusion）の後半は、Angluin (1980) の tell-tale 条件の直接の帰結である。$L$ と $L\setminus\{b\}$ が同じクラスにあれば、$L$ の tell-tale は $b$ を含む。引用して folklore と明記すべきで、補題として証明を長く書く必要はない（R1.22「too trivial a corollary」型）。

本稿の新しさは「同じ固定 observer クラスに、コンパクトで薄い 2 標的を、まれな 1 本の木だけで違えて置く構成」（Thm 5.5）にある。Related work の最後の段落ですでにそう書かれているが、導入で言うべきである。

**提案（論文を強くする観察）**：Thm 5.5 の $L(G_n)$ は Lemma 5.2 により**型なしで代入可能**なので、自明な observer のクラスにも属する。自明な observer（1 元、affine）では Thm 4.4 により $L(G_n)$ の特徴標本は $\mathrm{poly}(n)$ である。つまり**同じ標的が、型付けでクラスを広げただけで指数のデータを要するようになる**。指数性は標的の複雑さではなく、クラスの拡大（$L\cap h^{-1}(F)$ が入ること）が原因である。これを 1 段落で述べると、R2.1 の「固定 typing を置く意義は何か」に正面から答えられる。

### M4. 著者自身の #1・#2 との関係〔R2.1 型、重複投稿の懸念〕

- 参考文献 `KuriyamaClass`（#2：「Which fixed typings give polynomial characteristic data? ...」）は**本文で一度も引用されていない**。#2 の要旨は「pseudovariety $\mathbf V$ で多項式 ⇔ $\mathbf V\subseteq\mathbf{LG}$」であり、本稿の Thm 5.12（全元命名の半群：P ⇔ local group）と主張の形がほぼ同じである。編集者・査読者が両方を見れば、重複を疑う。
- §6 の「we count expanded nodes, not the length of a projected string」は、半群 observer では区別になっていない。Σ_S（定数と 2 項 $f$）上の木では常に $\size t=2\,\size{\mathrm{yield}(t)}-1$ で、値は yield の積である。したがって $\tau(G,h_S)$ は、yield 文法の型別最短 yield 長の $2x-1$ に等しい。
- 他方、本当の違いもある。#2 の要旨は「$U_1$ 上の typing で型 1 の文字がちょうど 1 個なら多項式」と述べる。本稿の Σ_{U_1} は両元を命名しており（$c_1$ だけが型 1）、Thm 5.12 では指数になる（$f(x,y)$, $R=\{1\}$ が連言文脈）。文字列では $b\equiv bb$ の代入で長い $b^{2^n}$ を短い証拠から汎化できるが、木では構造が与えられるので圧縮できない。**この差こそが「木の設定は文字列の射影ではない」ことの最良の証拠**なので、明示的に述べるべきである（ただし #2 の定義・測度と正確に一致させて述べること。査読者は #2 本文を検証していない）。
- #1 の Prop 6.4（2 元半束で長さ $3\cdot2^n-2$）は Thm 5.5 の文字列版にあたる。引用して類比を明示する。

**要求**：導入に「#1・#2 との関係」を 1 段落置き、(i) 何を流用せず、(ii) 何が木に固有か（上の $U_1$ の差、群語・消約層、Σ3 分類）を書く。

### M5. 動機とクラスの広さ〔R2.1, R2.3, R2.5, R1.3 型〕

- **なぜ木か、なぜ既知の observer か。** 導入は 2 段落しかなく、動機がない。構造例からの CFG 学習（Sakakibara 1992）、XML・構文木、型検査器や素性計算器としての決定性ボトムアップ・オートマトンなど、observer が既知である状況を示すべきである。
- **クラスの広さ（R2.5 型の命題を追加）**：(i) $L=h^{-1}(F)$ はすべて h-代入可能（$h(t)=h(u)\Rightarrow\D_L(t)=\D_L(u)$）。(ii) よって $\bigcup_h\mathcal C_h^{\mathrm{reg}}$ は正規木言語全体（任意の正規木言語は有限 Σ-代数で認識される）。(iii) この合併は正例から同定不能である（TCS #1 の R1.10 回答と同じ注意）。学習可能なのは固定 $h$ の切片だけ、と明記する。
- **恒等文脈 $\hole$ の帰結**：$\hole\in\D_L(t)$ なので、$L$ の同じ型の 2 本の木は常に同じ分布を持つ。強い条件なので、定義直後に一文で注意する（TCS #1 の R1.11 で空語が問題になった箇所に当たる。木では空語の問題はないが、恒等文脈の効果は読者に見えにくい）。

### M6. 構成・冗長性・前方参照〔R1.2, R1.22, R1.30, R1.34, R2.4 型〕

1. **上界判定法が多すぎる。** Thm 3.10（キャンセル数）、Prop 3.11（費用順位）、Prop 3.12（層別キャンセル）、Thm 3.13（合同）、Thm 3.14（逐次アーベル）、Thm 3.17（消約）の 6 つが並ぶ。しかし本稿自身が Thm 5.10 の末尾で「Σ3 では P ⇔ 可解で、Cor 3.15 が多項式側を一様に証明する」と述べている。Prop 3.11・3.12 は Σ3 の証明書のバケット（12＋12 件）にしか使われない。**本文は Thm 3.13・3.14・3.17、Cor 3.15・3.18 を軸にし、3.11・3.12 は付録か削除**を勧める。Thm 5.10 の項目 2 も「可解（Cor 3.15）」で一本化できる（証明書形式の変更が必要なら付録で）。
2. **§5 に分類が混在している。** §5「Exponential evidence bounds」の中に、上界側を使う Thm 5.12（(4)⇒(2) は上界の議論）と Thm 5.10 がある。§6「Classifications」（2 元・Σ3・半群）を独立させると、R1.34「consolidate」に応えられる。Thm 3.20 も §6 に移すとよい。
3. **前方参照**：
   - 性質 P が Thm 3.14 で「defined below」とされ、定義は §3.4。
   - Thm 3.17 の証明と §3.3 の本文が Prop 5.8(2)（§5.3）を参照している。参照されているのは「根で全感受的なら内部ノードでも全感受的」という 1 行の事実なので、Definition 3.9 の直後に置く。
   - 台集合 $B$ が §3.3 で予告なく使われる（§2 では $A$）。
4. **繰り返しの限定句**：「whose nonterminals are all productive」が Thm 3.6, 3.10, 3.11, 3.12, 4.4, Cor 4.5, Lemma 5.2 と Property P の定義で繰り返される。§2 で一度規約にする（TCS #1 の R1.17・R2.4 とまったく同じ指摘）。
5. **自明な補題**：Lemma 3.5 の前半は鳩の巣、後半は Davenport 定数の定義そのもの。Lemma 2.2 は標準的。Lemma 5.11 は Rees 座標の標準的事実で、(4)⇔(5) も標準（本稿自身が Howie・Almeida らを引いている）。引用で済ませるか、1 行に縮める（R1.22・R1.35 型）。

### M7. 記号の多重使用〔R1.2「inconsistent use of metavariables」, R1.33 型〕

TCS #1 で R1 が最も強く求めた点である。本稿では次のとおり。

| 記号 | 用途（出現箇所） | 提案 |
|---|---|---|
| $\rho$ | 規則（§2 の $\nrm G$）、費用順位（Prop 3.11）、代表木 $\rho_x$（§4）、ground term（Thm 5.5）、Rees 合同 $\rho_I$（Thm 5.12） | 規則 $\pi$ か $e$、順位 $\mathrm{rk}$、代表 $\omega_x$、ground term $t_R,t_N$、Rees 合同 $\equiv_I$ |
| $S$ | 開始記号 $S_0$、標本 $S$、部分集合 $S\subseteq B$（Def 5.4）、半群 $S$、穴の数 $s$・類サイズ $s$ | 標本 $D$ か $X$、部分集合 $V$、類サイズ $\ell$ か $k$ |
| $K$ | 特徴標本、順位上限 $K$、合同類 $K_i$、極小イデアル $K$ | 極小イデアル $I_{\min}$、類 $C_i$ |
| $\D$, $D$, $\mathsf D$ | 分布 $\D_L$、非葉値集合 $D$、Davenport 定数 | 非葉値集合 $V_{\ge2}$ |
| $B$, $\B$ | 台集合（§3.3）、実現値 $h(\T)$（§5）、big node 集合（証明）、集合駆動作用素 $\B$ | 台集合は $A$ に統一、実現値 $A_h$、big nodes $\mathcal V$ |
| $N$ | 非終端記号集合、ノードの非終端記号 $N(v)$、$G^h$ の状態数 | 状態数 $n_h$ |
| $\kappa$ | Davenport 由来の定数、ground term $\kappa$（Thm 5.5） | ground term を改名 |
| $\tau$ | 型別厚さ、右平行移動 $\tau_s$（Lemma 5.11） | 右平行移動 $\lambda_s$ 等 |
| $P$ | 規則数、性質 P、Rees 行列 $P$、接頭積 $P_j$ | 性質を $\mathsf{Poly}$/$\mathsf{Exp}$ |
| $m$ | 非終端記号数、極大元（Cor 5.6）、レベル番号（Thm 5.5）、$\size S+1$（Thm 5.12） | 局所的に $j$, $e_{\max}$, $M$ |
| $R$, $r$ | 規則集合、連言集合 $R$、元 $r_0$、最大アリティ | 連言集合を $U$ に |
| $J$ | jointly free 集合、高さ閾値 $J$（Thm 5.5） | 閾値 $j_0$ |
| $\theta$ / $\vartheta$ | 厚さ / 合同 | 合同を $\alpha,\beta$（可換子理論の慣用） |

特に、**台集合 $A$ と実現値 $h(\T)$ の混同は数学に関わる**。h が全射でないとき、Thm 3.14・3.17 の合同は全台集合上で、連言文脈（Def 5.4）は実現値上で定義される。Thm 3.20 と Cor 5.7 の「onto」仮定の意味もここに依存するので、記号を分けるべきである。

### M8. 計算主張・形式化・開示〔R2.4, 編集方針〕

1. §3.3 末尾の「576 個中 384 個は非可解」「それらは逐次可解ですらない」は、Σ3 と違って再現パッケージに証明書がない。査読者は独立計算で、384 個が「単純かつ非 affine」なラテン方陣であることを確認した（§6）。有限 quasigroup は Mal'cev なので、非 affine ⇔ 非アーベルとなり、非可解までは従う。しかし「384 個すべてが逐次可解でない」は Example 3.19 の Q4 でしか示されていない。証明書を付けるか、主張を「Q4 は逐次可解でない」に弱める。
2. 「Most exponential observers already have a conjunctive context on a two-element set」：Σ3 での数値（18,582/18,606）以外に根拠がない。「On Σ3, ...」と限定する。
3. **Lean 形式化への言及がない。** `formalization/THEOREM_MAP.md` によれば、番号付き 31 項目中 30 項目が axiom 監査済みで、Prop 4.3 だけが部分証明である。これは強い利点なので、Data and reproducibility に範囲（何が形式化済みで、何が未完か）を明記して言及することを勧める。言及しないなら、本文の主張は手証明だけで立つように保つ（現状そうなっている）。
4. AI 利用開示の「Author review draft: the author has yet to verify ...」は投稿前に必ず確定する。Elsevier の定型文に合わせる。
5. タイトル頁の日付、`KuriyamaTCS1` の「Manuscript under review」は投稿時に更新する。

---

## 4. 正しさの検証（各結果）

| 番号 | 判定 | コメント |
|---|---|---|
| Lemma 2.2 | ✓ | 標準。 |
| Prop 3.1 | ✓ | AND $2^{n+1}-1$、XOR $2n+1$ を $n\le5$ で全数確認。非代入可能性の文脈 $c_n$ も正しい（$b$ の深さが $A_0$ を強制する）。 |
| Lemma 3.3–3.5 | ✓ | 非可換の場合の連続ブロックの扱いが正しい（$F_U=(\prod\varepsilon_j)F_\emptyset$ は連続ブロックで 1 になる）。 |
| Thm 3.6 | ✓ | 経路上の対の相異、反鎖 < κ、数え上げ $\size t\le\size B+((r-1)\size B+1)\theta$ はすべて正しい。 |
| Remark 3.7 | 削除推奨 | 「The draft version of this bound ...」は改稿履歴で、論文に書くことではない（TCS #1 の R1.14「stray phrase」型）。最後の pumping 評価だけ残す。 |
| **Prop 3.8** | **主張が言い過ぎ** | 直前の文「The linear dependence on μ cannot be removed」を、この例は示していない。例では $\theta=m$ なので $\tau=mq=q\theta$ であり、固定 observer では θ だけの線形評価と矛盾しない。μ 依存（θ だけでは抑えられないこと）を示すのは、むしろ **Prop 3.1 の XOR**（$\theta=1$, $\mu=2n+2$, $\tau=2n+1$）である。Prop 3.8 は「Thm 3.6 の定数 $(q-1)$ がほぼ最良」の例として述べ直す。 |
| Thm 3.10 | ✓ | 定義 3.9 で $p_i\ne p'_i$ を要求しないが、等しければ全感受的でないので問題ない。 |
| Prop 3.11 | ✓ | 例外子の連鎖が相異な対を辿るので長さ ≤ μ。$M_k$ の単調性は暗黙に使っているので一言要る。 |
| Prop 3.12 | ✓（記述が圧縮されすぎ） | 「階数 > k の子は J 内にしかなく小さい」という論点を明記すべき。 |
| Thm 3.13, 3.14 | ✓ | 3.14 の $v_a=v_b$ から $C_\emptyset=C_{\{a+1..b\}}$ への置換は定義の順序と整合している。 |
| Cor 3.15 | ✓ | 漸化式と $O((rmqs)^\ell(\theta+1))$ は正しい。「solvable ⇒ sequentially solvable」の説明も正しい。 |
| Lemma 3.16, A5 の段落 | ✓ | $\pi(x,y_1,y_2)=y_1xy_2$ による非アーベル性は正しい。 |
| Thm 3.17 | ✓ | $\size{X_v}$ が分岐ノードで厳密に減少する議論は正しい。Prop 5.8(2) への前方参照は M6 参照。 |
| Example 3.19 | ✓ | ラテン方陣・可換性・合同が 2 つだけであること・$\pi$ の 4 値・対称性の議論をすべて計算で確認した。$\kappa_D\le1+2^2=5$。 |
| Thm 3.20 | ✓ | 2 次差分、8 個の非 affine 関数の標準形、否定ガジェット（$\alpha\ne\gamma$ と $\alpha=\gamma\ne\beta$ の両場合）を確認した。 |
| Thm 4.2, Prop 4.3 | ✓ | $\sim$ は恒等文脈を含むので、同型の標本要素は常に併合される（意図どおり。M5 の注意を参照）。文脈 ID の帰納も正しい。 |
| Thm 4.4, Cor 4.5 | ✓ | 葉規則（$k=0$）・多重規則・開始状態をすべて扱っている。TCS #1 の R2.8（終端規則の完全性の穴）に当たる穴はない。要素サイズ $\le N(1+r\tau)$、$O(\nrm G^3(\theta+1))$ も正しい。 |
| Remark 4.6 | ✓ | M2(c) により Proposition 化を推奨。 |
| Lemma 5.1 | ✓ | Angluin 1980 を引用（M3）。 |
| Lemma 5.2 | ✓ | (R) の向き（同じ左辺で 1 か所だけ違う 2 規則を禁止）が reset-free と一致している。「Role lemma」という名は非標準なので「Reversibility lemma」等が望ましい（R1.6 型）。 |
| **Thm 5.5** | ✓（記述の誤り 1） | 根での分割（$\Delta(S',S')\subseteq S'$、$R'$ が非空真部分集合）、(D) の部分項の高さ・深さの議論、(R) の 2 位置の相違を確認した。**誤記**：「$h(\kappa)\in S\setminus R'$」は「$S'\setminus R'$」（直前で $S'$ に置き換えると宣言している）。証明は 1.5 頁と密なので、(D)(R) の検証を独立の補題に切り出すことを勧める（R1.12 型）。 |
| Cor 5.6 | 曖昧 | 「a binary operation on the realized image」が $f\in\Sigma_2$ の制限なのか項演算なのかを明記する。semilattice の向き（meet）も明記する。 |
| Cor 5.7 | ✓（文の量化が曖昧） | M2(b)。 |
| 具体対 $M_n$ | ✓ | $\size{\beta_i}=2^{i+2}-3$、θ $=4i-1$ を $n\le5$ で確認した。状態 $X_a$（葉 $a$）を明示すべき。 |
| Prop 5.8 | ✓ | (2) の「固定点計算」は capped count closure として明記する（検証器 README の説明を本文に要約）。 |
| Prop 5.9 | ✓ | 固定 Σ で多項式。 |
| Thm 5.10 | ✓（再現済み） | 18,582/24/837/12/12/216 を再現した（2.0 秒）。和は 19,683。2 元部分集合の 18,582・両方 18,558・片方のみ 24＋24 も整合する。 |
| Lemma 5.11, Thm 5.12 | ✓ | (3)⇒(4) の $e'=(eke)^\omega$、$S^{\size S+1}\subseteq K$、$\vartheta_H$ と矩形帯の層、Rees 合同の層（左右の積が零に落ちる）をすべて追った。Thm 5.12 の主文後半（「Hence ... Otherwise ...」）は系として分ける。 |

---

## 5. TCS #1 の R1/R2 指摘に照らした点検表

| #1 での指摘 | 本稿での状況 | 対応 |
|---|---|---|
| R1.1 学習器の正しさ、既存枠組みの特殊化 | 学習器は正しい（Remark 4.6）。ただし Fernau 2007 の特殊化であることを書いていない | **M1**, M2(c) |
| R1.2 長さ・記号の不統一 | 長さは 20 頁で妥当。記号の多重使用は深刻 | **M7** |
| R1.3 分野内の位置づけ | 導入 2 段落、関連研究は末尾のみ | **M1, M5** |
| R1.4 非標準記法の定義 | observer・expanded・$\mathcal C_h^{\mathrm{reg}}$ は定義済み。ただし要旨の「expanded nodes」は本文 §6 まで説明がない | 要旨で「（DAG 共有なしの）ノード数」と言い換える |
| R1.5 貢献の列挙と未定義語 | 3 項目で良い。ただし項目内に conjunctive two-hole context, sequentially abelian, cancellative layer, locking sequence が未定義のまま出る | 平易な言い換えを添える |
| R1.6 標準名 | Davenport、0-reversible は良い。「Role lemma」「observer」は非標準 | 改名か標準名の併記 |
| R1.7 順序独立性の誤主張 | 主張なし（BC と TxtEx の区別は正しい） | ― |
| R1.8 用語の氾濫 | switch configuration, fully sensitive, cancellation number, cost ranking, jointly free, admissible, valid, layered, big node, gadget, template, rooted, basic translation, group-word extension … | 証明局所の語（big node, gadget, template, valid）は名前を付けずに書く |
| R1.10 固定 h の切片と合併の学習不能性 | 合併に触れていない | **M5** |
| R1.11 空語の扱い | 木では不要。ただし恒等文脈の帰結を注意すべき | **M5** |
| R1.12 長い証明 | Thm 5.5 の証明 | 補題に分割 |
| R1.13 「given as data」 | 「The observer is fixed and known」→「表で与えられた有限 Σ-代数を固定する」 | 小修正 |
| R1.14 迷い込んだ文 | Remark 3.7 の「draft version」、Thm 5.10 後の「a random search ... had first found this family」、§2 の「the companion papers」 | 削除・自己完結化 |
| R1.17/R2.4 繰り返しの限定句 | 「all nonterminals productive」が 8 回 | **M6-4** |
| R1.21/R2.4 使用前の定義 | 性質 P、Prop 5.8(2)、台集合 $B$ | **M6-3** |
| R1.22/R1.35 自明・周知の補題 | Lemma 3.5、Lemma 5.1 後半、Lemma 5.11、(4)⇔(5) | 引用で短縮 |
| R1.24/R1.25 収束の証明 | Remark 内の短い証明 | Proposition 化 |
| R1.29 定理文の数学化 | Cor 5.7・Thm 5.12 の「Equivalently」 | **M2(b)** |
| R1.30 計算量の節 | Prop 4.3 は 1 段落で良好 | ― |
| R1.33 記号・文字の選択 | ground term に ρ・κ | **M7** |
| R1.34 節の統合 | §5 に下界と分類が混在 | **M6-2** |
| R1.37 関連クラスとの包含 | Clark の congruential に当たるものとして、Fernau δ-DT との一致を述べるべき | **M1** |
| R2.1 設定の意義 | 動機の記述なし | **M3（観察）, M4, M5** |
| R2.2 使われない成分 | 費用順位・層別は Σ3 の 24 件のためだけ。Prop 5.9 の多項式時間は計数のためだけ | **M6-1** |
| R2.3 クラスの広さ | 記述なし | **M5** |
| R2.5 認識可能言語 ⇒ 代入可能 | 記述なし | **M5** |
| R2.8 完全性の穴 | Thm 4.4 に穴なし | ― |
| R2.10 系の冒頭で固定準同型 | Cor 4.5 は「If h is a linear group observer」で良好 | ― |

---

## 6. 査読者による独立検証のログ

スクリプトは `reviews/scripts/`、出力は `check_output_2026-12-06.txt`。

1. Σ3 検証器：`python3 -I verify_three.py --verify three-certificates.jsonl.gz`
   → `{'absolute': 18582, 'cancellation': 837, 'congruence': 216, 'layered': 12, 'ranking': 12, 'relative': 24}`（2.0 秒、gz の SHA256 は付属ログと一致）
2. 4 元 quasigroup：ラテン方陣 576、affine（$\mathbb Z_4$, $\mathbb Z_2^2$ 上の $\varphi x+\psi y+c$）192、単純 488、**単純かつ非 affine 384**、非単純で非 affine 0。本文の 384 と一致する。
3. Example 3.19：Q4 はラテン方陣かつ可換、合同は $0_B,1_B$ のみ。$\pi(0,0,0,0)=\pi(0,1,0,3)=0$、$\pi(1,0,0,0)=1\ne2=\pi(1,1,0,3)$。
4. Prop 3.1：AND/XOR の τ を $n=1..5$ で厳密計算し、$2^{n+1}-1$／$2n+1$ と一致した。
5. 具体対 $M_n$（AND）：$\tau(X_n,1)=2^{n+2}-3$、θ $=4n-1$（$n=1..5$）。
6. $f_2$ の櫛：$k=1..6$ で全感受的（$\kappa_D=\infty$ の根拠）。
7. Prop 3.8：$m\le4$, $q\le5$, $\gcd=1$ で $(\theta,\mu,\tau)=(m,mq,mq)$。
8. pdfLaTeX 2 回で未定義参照・overfull なし、20 頁。

---

## 7. 細かな指摘（Minor / typo）

1. 要旨：「Tree sizes count expanded nodes」の expanded が未定義。
2. §1：「We measure expanded node count, the total nodes ..., and the largest datum ...」の 3 項目の並列が読みにくい。
3. Definition 2.1 の引用：Clark–Eyraud 2007 は文字列の論文。木の代入可能性は Yoshinaka 2015 §6.1（と Kasprzik–Yoshinaka）を主に引き、正規の場合は 0-可逆性（Sakakibara、Fernau）と一致することを添える。
4. §2 Learning model：RTG の定義は開始記号 1 個で単位規則なし。$\B_h$ は複数の開始記号を出力するので、「fresh start symbol」の際に単位規則を避ける方法（開始クラスの規則の複製）を一言書く。
5. §2：特徴標本の定義を「this is the definition of the companion papers」で済ませず、自己完結にする（すでに定義は書いてあるので、この句を削る）。
6. Thm 3.6：$r=0$（全規則が葉）の退化した場合に $1+(r-1)\theta=0$ となり、数え上げの式の中間項が負になる。結論は正しいが、Cor 3.15 と同様に「$r=0$ なら $\tau=\theta=1$」と別扱いにする方が読みやすい。
7. Thm 3.17：仮定「$r\ge2$ bound the arities」の $r$ は Σ のアリティ上限で、文法の $r$ とは別物。記号を分ける。
8. Prop 3.11：「except at most one, for which $\rho(q_j)=\rho(p)$」は、「J の外の位置はすべて階数 $\le\rho(p)$ で、等号は高々 1 か所」と書く方が明確。
9. §3.3 の「congruences that are abelian in the usual sense are abelian here」は「線形多項式に制限した term condition は通常の term condition より弱い」と書く方が正確。
10. Thm 5.10：ラベルが `prop:three` で、種別は Theorem。`thm:C` も Lemma 5.1（ソースの整頓）。
11. Thm 5.10 の後：「a random search over layered grammars had first found this family」は削除。
12. Prop 5.8(2)：$\size B2^{\size B}$ は $\size B\cdot2^{\size B}$ と書く。
13. 参考文献：
    - `Fernau2007` に巻号頁がない → RAIRO ITA 41(4):351–374, 2007, doi:10.1051/ita:2007030。
    - `Fernau2007` と `KuriyamaClass` は本文で未引用。
    - 追加すべき文献：Angluin 1980（Inf. Control 45:117–135）、Angluin 1982（JACM 29:741–765）、Fernau 2003（TCS 290:1679–1711）、Knuutila–Steinby 1994（TCS 129:337–367）、de la Higuera 1997（Machine Learning 27:125–138）、Eyraud–Heinz–Yoshinaka 2016、木オートマトンの標準文献（Gécseg–Steinby 1984 または Comon ら TATA）。#1 の Prop 6.4 も個別に引用する。
14. §6 の最後の段落（Open question）は節を立てるか、Conclusion として分ける。
15. 投稿形式：TCS（Elsevier）なら elsarticle での組版を推奨する（#1 と揃える）。

---

## 8. 推奨する改稿の優先順

1. **M1（Fernau）と M4（#1・#2）**：導入・関連研究・Contributions の書き直し。最優先。ここが通らないと、正しい数学でも新規性不足で reject になり得る。
2. **M2・M3**：学習モデルの書き分けと、「型付けによるクラス拡大が指数データを強いる」観察の追加。
3. **M7・M6**：記号表の整理、構成の再編（§6 分類の独立、費用順位・層別の付録化）、前方参照の解消。
4. **M5**：動機と、クラスの広さを述べる命題の追加。
5. Prop 3.8 の主張の修正、Thm 5.5 の $S'$ の誤記、Minor の各項。
6. **M8**：quasigroup 主張の証明書か弱化、Lean への言及、AI 開示の確定。

以上。
