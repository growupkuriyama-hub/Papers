# Round 2 原典照合・補助命題

2026-12-15. 読み直し対象は project Reader の原典複製。以下は原典の仮定を明示した比較であり、外部定理による主証明置換を達成したという主張ではない。

## 1. 通信計算量・因子化表現（Reader 17）
Mengel–Vinall-Smeeth, arXiv:2412.03199v2, Def. 5 / Prop. 7 p.6、Observation 9 / Lemma 10 / Observation 11 p.7、証明末尾 p.8（Reader 17 pp.7–9）。全語が同一長 n の CFG 言語を n|G| 以下の balanced rectangles で被覆する。非曖昧 CFG なら disjoint cover。一般 CFG の被覆部分は非曖昧性を要求しない。各有用非終端が固定長となる点が position annotation の根拠である。論文13では長さが可変なので、その annotation をそのまま使えない。

補助命題（証明済み、既存 Crossing の抽象化であって削減ではない）: 正の二分 CFG に対し、受理語を固定個数の非空指定片に分けて各片の先頭文字を印す。二印以上を持つ最小部分木は隣接した二印だけを持ち、その yield は一つの指定片全体と左右の fringe を含む。外側の指定片を固定したとき、非終端ラベルと二つの fringe 長を固定すれば、部分木の内部 yield と外側導出文脈を独立に選べる。したがって、同じ fringe 文字列を保持したまま、同じラベルの内部 yield を交換しても受理される。この矩形の独立性は等長性・非曖昧性を必要としない。既存 Crossing の交差順序 X_i X_j Y_i Y_j においては選ばれた片の相方が部分木の外にあり、異なる対応添字を一つの矩形に入れると禁止された hybrid ができる。M² 個の添字対を 3NM(Λ+1)² 個の記録で区別する既存証明を回収できる。新しい次数改善ではない。

補助命題（証明済み）: 固定型の語を行、文脈を列とする有限0–1受理行列を考える。Sub_1(s) により行の支持は同一か互いに素。非空の相異なる行支持の個数 k と、1-rectangle cover の最小個数、および実数上の行列 rank は一致する。上界は支持ごとに矩形を作る。下界は各支持から一つ選ぶ fooling set、rank は互いに素な非零支持の線形独立性による。列を制限したときは空行になった類を数えない。従ってこの通信量だけで短い代表の個数や長さを制御することはできず、CFG と長さ予算の橋が必要である。

Kimelfeld–Martens–Niewerth, ICDT 2025, Thm. 3.8, 3.9 p.20:9（Reader p.29）、Def. 4.9 / Thm. 4.10 p.20:12（Reader p.32）。uniform-length ECFG と uFR の同型対応、追加条件 disjoint positions の対応、variable-length factorized relations と有限言語を表す ECFG の対応。再帰的な一般 CFG の指定部分語・文脈の個数評価を直接与えない。有限長切断だけでは元の grammar size との一様な橋が失われ得る。

## 2. Newtonian Program Analysis（Reader 19）
Esparza–Kiefer–Luttenberger, JACM 57(6), Article 33 (2010), §7.1 Lemma 7.5 pp.33:35–37（Reader pp.105–107）、Thm. 7.7 p.33:37（Reader p.107）。後者は ω-continuous commutative idempotent semiring 上の n 変数の多項式系で Newton 近似が n 段階で最小不動点に達する。Lemma 7.5 の pump-tree 移動は積の可換性に依存する。統語合同は一般に非可換であり、Parikh 化は順序を消す（例 L={ab}、自明型で ab と ba は区別される）。n が文法の変数数である以上、収束段数を実際の展開語長上界と同一視してはいけない。適用は未証明。

## 3. NTS・Clark-congruential（Reader 19 / 04）
Boasson–Sénizergues (1985), Def. 1 p.334、Property 1 / Prop. 1 p.335、Prop. 2 p.337（Reader 19 pp.315–316,318）。NTS は導出と逆導出の両方向による sentential form の閉性を要求し、NTS 言語は congruential、かつ deterministic。Kanazawa–Kappé, PMLR 93 (2019), Def. 3 p.6、Lemmas 4–6 pp.6–7、Thm. 12 p.11（Reader 04 pp.132–133,137）。CC は非終端言語が統語合同類に含まれること、Lemma 4 は congruential 性、Thm. 12 は CC 文法に対する統語合同・言語同値の決定可能性を与える。NTS と CC の文法レベルの相違を維持する。

反例（証明済み）: 正の trim 二分文法 S→XD|ZT, X→AY, Y→BC, Z→AB,T→CD,A→a,B→b,C→c,D→d は L={abcd} を生成し、全非終端 yield 集合は singleton なので CC。X から abc を生成し、a,b を逆規則で A,B にして AB を Z に戻せば Zc に達するが、X から Zc は通常導出できない。従ってこの CC 文法は NTS ではない。言語そのものが NTS でないとは主張しない。

有限合同提示（条件付き証明済み）: trim な型分割 CFG の各非終端 X に全 yield と型付き分布同値な任意の正語 r_X を選ぶ。各規則 X→YZ / X→Y / X→a に対応する r_X=r_Y r_Z / r_X=r_Y / r_X=a を生成関係とする合同 C は型付き統語合同に含まれる。導出に関する帰納法で全 yield が r_X と C-同値。逆包含は開始代表の分布同値から従うので L+ は開始代表の C-類の合併である。これは Lemma 4 型の既存機構の量的応用であり、全統語合同が C と一致することや合流性は主張しない。既存短代表の上界と正の二分化を前提に、関係式の総長は O_s(|G|^5 T_G^3)。短代表自体の独立構成ではない。

## 4. 統語半環（Reader 05）
Polák (2001), Syntactic Semiring of a Language, §2 pp.2–3、Prop. 2 p.4、Prop. 5 p.8（Reader 05 pp.3–5,9）。有限非空集合についての F(L) は全構成員が受理されるという conjunctive semantics であり、existential union-of-distributions と区別する。Prop. 2 は有限 idempotent semiring による認識と通常の recognizable 性の同値。Prop. 5 は ordered syntactic monoid の埋込み。固定型で異なる生きた分布類を混ぜると共通文脈の集合（intersection）は空になる。一方、existential union は相異なる生きた同型類の集合を識別できる（支持が互いに素だから）。いずれも代表長を直接制御しない。C5 の型付き部分変換表現の方が今回の目的に直結する。

## 5. 採否
新規主証明 R1–R4 は外部の大定理を新たに仮定しない。A1、型付き代入可能性、有限半群の初等的事実、既存 Sites と Exchange に依存する。Reader 07 / 16 の追加定理の本格的な帰着は未実施。文献利用は上の範囲に限定し、PDF は転載しない。
