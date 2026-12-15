# 原典と適用範囲

日付は2026年12月16日。合本の頁は1始まり。Project の v33 索引を案内に使い、記載内容は下記の該当本文で確認した。全蔵書や全ページを通読したという意味ではない。私蔵 PDF は再配布しない。

[Research-Library](https://github.com/growupkuriyama-hub/Research-Library/tree/95d76690e65165b90a8fd01f78b6f7229805f5df) の main で確認した catalog.yaml は172項目で、v33 の全収録表とは異なる。REF-02-04, 03-22, 06-04, 14-02, 14-03, 14-05, 15-03 はここから原典を直接取得し、全七件で台帳 SHA-256 と一致。19巻の論文は同台帳に個別登録を確認できなかったため提供合本を使った。書誌版と著者原稿の頁は混同していない。

## 帰着に使用した箇所

|原典・版・場所|何を借りるか|この研究で必要な橋渡しと量的効果|
|---|---|---|
|J.-É. Pin, Mathematical Foundations of Automata Theory, 2025-03-24, V, Thm 1.9(4), pp.102–103、07巻117–118頁。Prop 4.37 p.117、同132頁も参照|有限半群で同じ J 類かつ左整除の一方向があるとき L 類が等しい|語の型の有限半群だけに適用。接頭積 $p\in S^1 x$ の深さが $x$ と同じなら $x\in S^1p$。よって $p$ を固定する右乗数は $x$ も固定する。最小冪等元の箇所でも同じ事実で足り、V 章全体の構造論は不要。外部定理自体は CFG の出現を与えない。|
|J. Berstel, D. Perrin, C. Reutenauer, Codes and Automata, 2009-01-14 手稿、Prop 1.3.1, 1.3.3 p.7、15巻44頁|原始根の一意性、共役類の大きさ|$xy$ の回転が $|x|$ で固定なら原始根長が $|x|$ を割る。単一の可換ファイバーは一原始語の冪に入る。等長相異語は非可換。同期マーカー・指定型・パディング・部分置換の結論はここからは出ない。|
|P. Gawrychowski, D. Krieger, N. Rampersad, J. Shallit, Finding the Growth Rate of a Regular or Context-Free Language in Polynomial Time, IJFCS 21 (2010), Thm 1, Lemma 2 pp.598–599、15巻646–647頁。Thm 14 pp.607–608、同655–656頁|トリム NFA の多項式増大と各状態のループ言語の可換性、線形時間判定。Thm 14 は NFA の**補言語**の指数増大判定|命題2.11で初めて対象を具体的な正則言語にする。全頂点を始点・終点にし空語は無視。単一初期状態が必要なら初手を複製し、孤立点を除く。一般の増大判定が適用できる。今回は成分内決定性から分岐の有無だけで足り、長さ別有界まで自証。Thm 14 と本稿の PSPACE 問題は異なる。|
|H. Seki, T. Matsumura, M. Fujii, T. Kasami, On multiple context-free grammars, TCS 88 (1991), Thm 3.7, 3.9(3), pp.203–204、03巻14–15頁|MCFL の半線形性と正則交差の構成|証明は DFA。パターンでは ε 辺を消した NFA の走行を**選んで**付す。元の各成分の両端だけで注釈数 $Nn^{2f}$。無制限ランクで規則列挙の多項式時間までは出ない。§8 には DFA 版で十分。|
|K. Vijay-Shanker, D. J. Weir, A. K. Joshi, Characterizing structural descriptions produced by various grammatical formalisms, ACL 1987, §4.2 p.109、03巻914頁|線形・非消去な構成で記号数が加法的。番号付き定理ではなく節内の議論|標識積との交差**後**に子と記号を並べる CFG へ。順序を捨ててよい時点を明確化。旧記録の p.108 は §4 冒頭で、§4.2 の掲載頁は p.109。|
|J. Esparza, P. Ganty, S. Kiefer, M. Luttenberger, Parikh's Theorem: A simple and direct automaton construction, arXiv:1006.3825v3, Thm 1.1 p.3、19巻19頁|CFG と Parikh 同値な有限オートマトンの実効的構成|正則式の和・連接は半線形集合の和集合・和。星では使用する線形成分の部分集合を選び、各基点を一回、以後その基点と各周期を任意回用いる。よって実効的半線形化。係数の多項式数値上界は出ない。|
|S. Ginsburg, E. H. Spanier, Bounded ALGOL-like languages, Trans. AMS 113 (1964), Lemma 2.6 p.340、14巻143頁|有界式を指数字母へ戻す発想|原典の ALGOL 型言語への補題を一般 MCFG にそのまま適用しない。位置付き字母への有限置換を規則ごとに全列挙し、標識付き積と正則交差して第一位置だけを数える。Stage 7 B2 の有効性の懸念を解消。|
|S. Ginsburg, E. H. Spanier, [Semigroups, Presburger formulas, and languages](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-s.pdf), Pac. J. Math. 16 (1966), Thms 1.2 p.287, 1.3 p.288|文の決定可能性と半線形記述との実効的相互変換|同じ指数ベクトルを使う Boolean 条件を存在量化する。零ベクトルは空語ビットから決定。決定可能性だけを結論する。|
|R. Yoshinaka, [General Perspective on Distributionally Learnable Classes](https://aclanthology.org/W15-2308/), MOL 2015, §2–3 pp.88–89, Lemma 1 p.89, Assumptions 1–3 p.90, Example 3 pp.90–91, Def.1 p.91, Thm 1, Algorithm 1, Lemmas 2–3 p.92、02巻53–57頁|正例による多ソート代入可能言語の同定。SubstP と SubstD を区別。p.92 の証明では文脈名を用いる|付録Aで型付きソート・単一出力ソート・定数・到達文脈用単項規則を与える。Lemma 3 の記号は証明中の文脈名で読む。実際に導出されない短い名前も補助文法では導出される。比較先が非文法的でも Lemma 2 の帰納が有効。上限固定時に限り各演算の計算、所属、部分構造・文脈・演算列挙が多項式。正規形からの逆像、総費用、反復による固定は追加証明。|
|M. Krötzsch, T. Masopust, M. Thomazo, [On the Complexity of Universality for Partially Ordered NFAs](https://doi.org/10.4230/LIPIcs.MFCS.2016.61), MFCS 2016, Thm 3 p.61:4、証明 pp.61:4–6|二文字でも部分順序 NFA の全称性は PSPACE 完全|通常の NFA を出力してよいのでより狭い入力族から出発できる。補うのは固定正則言語だけ。三ビット符号は線形増加。検査分類への還元は付録Bで別証明。|
|TCS-D-26-00494 R1 凍結稿、Prop 6.4 本文 p.13、Appendix C の末尾 p.25、PDF 29・41頁|五文字の木族と特定型での不可避性|木族を再利用。自由な二語を持つ任意の露出値への埋め込み、指定両端を伴う可変長同期、独立検査は新たに証明する。凍結稿と arXiv v5 のバイト同一性は仮定しない。|

## 直接の置換を見送った原典

|原典|適用上の障害|
|---|---|
|W. Ogden, R. J. Ross, K. Winklmann, SIAM J. Comput. 14 (1985), Def.1, Remark 1, Lemma 1 p.411, 番号なし Interchange Lemma p.412、14巻86–87頁|等長集合と揃えた絶対位置。現行の固定する縁は片ごとの相対位置。交換片が目的の一添字だけを変えることは定理の結論にない。従って交換の短い直接証明を残す。|
|T. Yamakami, Swapping Lemmas for Regular and Context-Free Languages, arXiv:0808.4122v2, Lemma 4.1 p.6、14巻96頁|無限 CFL、固定長層、位置ごとの部分語密度条件が必要。有限困難族や短い外側を含む交差語族にそのまま適用できない。|
|Y. Filmus, Lower Bounds for Context-Free Grammars, 提供プレプリントの日付2015-04-19、Lemma 2 p.3, Def.3 p.3, Prop.6 pp.4–5、15巻22–24頁|長さ尺度で部分木を選び交換可能なクリークを抑える発想は近い。共通の大きな外側も候補になり得る。相手を外す四印条件は別途必要。台帳年を手稿の日付と混同しない。|
|E. Shemetova, A. Okhotin, S. Grigorev, Rational index of bounded-oscillation languages, arXiv:2012.03567v1, Cor.1, Thm 1 p.6、14巻125頁|CNF と定数次元・有界振動の条件の下では文法変数数まで表に出た評価。ここで保証されるのは最短木の高さであり、定数次元の仮定はない。特別な CFG には役立つが一般の MCFL の上界を与えない。|
|C. Pasti ほか, On the Intersection of Context-Free and Regular Languages, arXiv:2209.06809v2, Thm 1 PDF p.5、06巻151頁|共通可換半環の WCFG と WFSA の導出と経路を保つ交差。強同値があっても最短展開長が小さいとは限らない。MCFG の成分幾何は Seki の方が直接的。|

古典的な正則増大、代入可能学習、交差、半線形性の各部分を独自の発見とは扱わない。新規性の候補は、検査で選別した同期直積とイデアル外の語の**完全な対応**、その判定・複雑性、最短充足から証拠への量的移行にある。網羅的な先行性調査の完了を意味しない。
