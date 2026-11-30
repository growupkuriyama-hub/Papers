# 論文09 独立差分査読 — 2026-11-30

対象：`growupkuriyama-hub/Papers` / `09_typed-fcp-fkp/main.tex`、`6dff73999a80e7787d382a3ab8a88f6940e1a755`（blob `556ab0bfad28147b92b81860359b8db1094ec39c`、2011物理行）。比較元 `ecee7cb4552a722ec9a29ae9f819eea3c55f9cd0`。GitHub API で対象ファイルの差分のみ抽出し、74追加・51削除を確認。行番号は対象コミットの物理行番号。
実読範囲：l.1–115（定義・カウンタ）、116–655、654–660、660–1175、1300–1415、1620–1700、1870–1895、1900–1960、1990–2011 の取得抜粋、および指定ファイルの全差分。全ソースは参照キー・番号の静的検査にも使用。差分外の定理の全面的再査読はしていない。
独立性：`research/`、`tools/`、`japanese/` は開いていない。旧査読文書を参照せず、GitHub への書き込みなし。数学的な数値実験は行わず、証明を再構成した（有限計算は証明の代用にならない）。
制限：添付と指定された `clark10a.pdf` は会話・Project ファイル一覧に存在しなかったため、[JMLR 出版社の原著 PDF](https://www.jmlr.org/papers/volume11/clark10a/clark10a.pdf) の本文・表紙のテキストを照合した。原著の画面取得は失敗。KY2017 は資料04 v3 の原著収録部分を確認。main.pdf は GitHub から取得して内部構造・テキストストリームを検査したが、描画しての全頁目視・ビルドログ確認はできていない。

**総合判定：修正が必要**

命題4.9・4.10自体を否定する反例は見つからず、以下の補足で証明を閉じられる。ただし新規 Open Problem 7.4 は尺度の退化で現状自明。一語核への限定、要約での型条件、Remark 5.6 の直接証明も投稿前に直すべき。主要結果の大規模変更は不要。修正英文は局所差し替えを意図し、説明の省略が穴を生む箇所では必要最小限の加筆を提案する。再組版して24頁以内になることは未検証。

判定：OK / GAP / FALSE / OVERCLAIM / UNCLEAR / UNCHECKED。FALSE は主張の誤り（ここでは「未解決」という位置づけ）、GAP は結論を否定せず補足を要する項目。非OKは findings.csv に同順で採番。P1–P6 の一部は同じ問題の別箇所。


## P1 — 命題4.10：一語核

| 行 | 主張・文 | 判定 | 根拠（一、二文） | 修正案（英文） |
|---|---|---|---|---|
| 965–970 | 命題の主張・同じ SPP | OK | 有限言語・一語核の仮定下で成立する。下記の短縮論法を補えば、同じ G と同じ成分 X_A を保つ。 | — |
| 973–975 | 最小導出木の深さ | OK | 成功導出中の同一非終端の再出現を考え、側枝を終端化した u,v が非空なら長さが増えるポンピング、空なら上側の部分木を下側で置換して節点数を減らせる。内部非終端節点は各道に高々 $\lvert N\rvert$ 個。 | — |
| 975–980 | 最大部分木・片側長さの上界 | GAP | 根が非終端の部分木に限定すべきで、p が空、p が全収量、切断が空収量の節点に接する場合の数え方が省略されている。下の再構成で同じ上界が得られる。 | For nonempty proper $p$, replace maximal nonterminal subtrees of nonempty yield inside $p$ by their kernels. The pieces are RHS children on the path to the last letter of $p$, hence at most $\rho\lvert N\rvert$. If $p$ is empty, do nothing; if it is the whole yield, replace the root. |
| 976–978 | 追加規則の soundness | OK | $k_A\in\{k_A\}\RL=X_A$ なので追加された終端規則も pre-fixed 条件を満たす。同じ SPP の初期成分の和が L のままだから $L(G)\subseteq L(G^+)\subseteq L$。Fact 2.3(a) にも同じ構成がある。 | — |
| 978–979 | D(p′) ⊆ D(p) | OK | $z\in L(G,A)\subseteq X_A$ より $\D(k_A)\subseteq\D(z)$。任意の外部文脈において、互いに素な置換箇所を右辺の核から元の収量へ一つずつ戻せる（空核語の挿入位置も元の順序で保持）。 | — |
| 980–983 | q の短縮と含意の合成 | GAP | 「alike」から読み取れるが、追加規則を用いた木の節点深さをそのまま用いると長さの議論は保証されない。$p\prime tq\in L(G)$ なので元の G の最小木を取り直し、$\D(q\prime)\subseteq\D(q)$ を得れば、二つの包含の合成は正しい。 | Apply the same argument to $q$ in a smallest $G$-tree for $p\prime tq$. Then $p\prime xq\prime\in L$ implies $p\prime xq\in L$, hence $pxq\in L$. |
| 968–970,981–982 | 短い文脈の closure・定数 | OK | $\D_B(t)\subseteq\D(t)$ は closure の逆向き包含を与え、拒否文脈の短縮で反対方向。非因子なら両文脈集合が空で両 closure は $\Sigma^*$。有限アルファベットなので $C_A$ 有限。$a=\rho\lvert N\rvert,m=\max(\kappa,1)$ とすると $a\ell\le 2a^2m\le2(am)^2$。 | — |
| 970,982–983 | likewise typed | OK | Lemma 3.6（l.639–660）の同値で untyped SPP に移し、$C_A\Lc=\{k_A\}\RL$ を得る。両辺を $F_{\tau(A)}$ で切れば元の typed SPP と一致する。Def. 3 の提示形式 l.574–581 と整合。 | For typed SPPs, apply Lemma~\ref{lem:reduction} and intersect each resulting component with its fibre. |
| 985–987 | CEH2010 との接続 | UNCLEAR | 包含は正しいが、それだけで置換後が L に属するわけではない。例えば $L=\{a\},z=a,k=b$ なら包含は成立するが $b\notin L$。ここでは SPP が安全な置換を保証し、CEH では核の導出可能性が保証する。Def.24 の追加条件との区別は P5。 | The context inclusion used here is the one in \citet[Def.~24]{ceh2010}, with a singleton kernel per nonterminal. |
| 987–988 | 無限言語では偽 | UNCLEAR | KY2017 Prop.2(i) の反例は strong 1-FKP だが有限フレームによる very weak FCP すらない。従って命題の一般化は偽。ただし無限言語すべてで失敗するわけではない。 | The conclusion can fail for infinite languages \citep[Prop.~2(i)]{ky2017}; for larger kernels see Open Problem~\ref{op:reverse}. |

**独立再構成（長さの穴を閉じる）**：$ptq\in L$ の最小木を固定し、$p$ が非空の真の接頭辞の場合、位置 $\lvert p\rvert$ の終端葉への道を見る。最大の非終端部分木で非空収量が $p$ 内にあるものは、道上の節点の子（道上の子を含む）である。残る $p$ の終端は同じ道上の RHS の子である。空収量の枝は数えなくてよい。従って圧縮後の各片は終端1文字又は長さ $\le\kappa$ の核であり、片数は $\rho\lvert N\rvert$ 以下。$p=\eps$ は長さ0。$p$ が全収量なら根を核で置換し、$p$ 非空なら $\rho\lvert N\rvert\ge1$。これは $t=\eps$ や $q=\eps$ も含む。右側も対称的に、新たな最小 G 木で行う。各置換で SPP により L の内部に留まり、D の包含で任意の外部文脈における逆置換が可能。$x\notin\{t\}\RL$ ならある $ptq\in L,pxq\notin L$ があるので短縮した $(p',q')$ も $x$ を拒否する。これで等式の反対向き包含が出る。

## P2 — 命題4.9：ちょうど一標識

| 行 | 主張・文 | 判定 | 根拠（一、二文） | 修正案（英文） |
|---|---|---|---|---|
| 920–926,937–939 | 最短語長と κ の下界 | OK | 深さ j の完全二分部分木を単項根＋無標識の子に替えると長さは $3\cdot2^n-3\cdot2^{n-j-1}$、最小は j=0。非空 L では初期成分の少なくとも一つが非空で、有限 L 上の空核の closure は空。核語は extensivity と soundness により L に属する。untyped は同じ議論、又は Lemma 3.6 を用いる。 | — |
| 940–944 | 非空収量の最下節点・ρ+ℓ | GAP | 通常の木では終端の子は空収量でない。「nonterminal children」と限定すれば最深の非空収量非終端 B を選べる。到達文脈で $X_B$ 有限、正の型のファイバー（untyped なら $\Gamma^*$）が無限なので C_B が空ではありえず、$uyv\in L^1_n$ から結論。仮定が使われるのはまさにここ。 | take a deepest nonterminal node with nonempty yield $y$, so $\lvert y\rvert\le\rho$. Its component is finite (Lemma~\ref{lem:reach}), but its ambient fibre (or $\Gamma^*$) is infinite, so $C_B\ne\emptyset$. |
| 927–932,945 | J_n の構成・個数・生成言語 | OK | 高さで帰納。無標識側は E_0 から E_{n-1} の n 規則。標識側 i=1 は単項1規則、i≥2 は単項1・二項左右2で $n+1+3(n-1)=4n-2$。2n 非終端、n≥2 なら長さ4の RHS が存在する。 | — |
| 945–953 | 任意の E_i 枠で高さを強制する補助主張 | GAP | f>0 の矛盾は、最初に閉じ直される祖先の親の他の子が p または q に全て残るため、もとの一つの子スロットが二つ以上に置き換わることによる。f=0 でも y が空や複数 term でないことを固定された arity から明示する必要がある。根の穴なら全語が term。下に再構成。 | If $f>0$, the corresponding ancestor slot is filled by at least two terms, while its siblings remain fixed (or there are two roots). If $f=0$, fixed siblings and arity force exactly one term in the hole, of height $i$. |
| 954–957 | strong 1-FCP・文脈長 | OK | c_i は根だけ有標識の語（i<n）なので穴の外に唯一の標識があり、穴は $w_i^*$ に限定。c′_i は無標識完全二分語の穴で外部は無標識、穴は P_i。長さはそれぞれ $3\cdot2^{n-1}-\lvert w_i^*\rvert$ と $3\cdot2^n-2-\lvert w_i^*\rvert$。後者 i=1 が最大 $3\cdot2^n-6$、前者 i=0 でもこれ以下。i=n は空文脈、i=1 の標識語は $\Lce\ta\Rce$。 | — |
| 957–961 | strong 1-FKP・端点 | OK | $w_i^*$ 自身が singleton closure に属し、c_i が上界を与える。標識核の任意の出現は Lemma 4.1 により高さ i の節点。外側は無標識、P_i の任意の要素で置換して標識数を保てる。c′_i により逆包含。i=n は根の唯一の出現なので文脈は空文脈だけ。核最大長は標識根の $3\cdot2^{n-1}$。 | — |

**独立再構成（枠の剛性）**：括弧列の還元で p の未閉鎖開き括弧と q の未対応閉じ括弧は各 d 個、元の穴の祖先列に一致する。置換語 y の内部で対応しない括弧は f 個の閉じ→f 個の開き（0≤f≤d）となる。f>0 なら最外側の閉じ直し・開き直しが親の同一の子スロットに二つの term を作る。他の子は p,q の完結した term として固定されるので、親の arity に違反する（最外根なら二根）。f=0 なら祖先列が変わらず、同じ子スロットと固定された他の子の個数から y はちょうど一 term。均一深度で高さ i が決まる。d=0 の根の場合も y が全語なので直接成立。これに標識数を課すだけで c_i/c′_i の等式が出る。

## P3 — 序論・未解決問題・結論の範囲

| 行 | 主張・文 | 判定 | 根拠（一、二文） | 修正案（英文） |
|---|---|---|---|---|
| 198–203 | ちょうど一標識なら gap がないという要約 | OVERCLAIM | 4.9(a) のフレーム下界には untyped 又は全正型ファイバー無限の制限がある。例えば長さが $3\cdot2^n-2$ 以下の各語を別の元とし、長すぎる積を零とする有限切断語モノイドで J_n を精密化して不要記号を除くと、各成分は singleton fibre であり空枠で強 FCP、ρ=4, ℓ=0 となる。さらに literal な積の退化は H08 相当の下記指摘参照。 | With exactly one mark, both sides require a long witness or rule (for frames, untyped or with infinite positive fibres; Proposition~\ref{prop:culminative}). |
| 203–204,1677–1678 | 逆向き gap の否定の範囲 | UNCLEAR | 4.10 は有限 L の指定 singleton-kernel 提示からの変換であり、total length の多項式上界ではない（短い枠の個数は制御しない）。一語核最適性も示さない。有限性・尺度を明示すべき。 | For finite languages, one-word kernel presentations admit quadratically bounded frame products (Proposition~\ref{prop:one-kernel}). |
| 1645–1649（関連 l.300–303,584–590） | Open Problem 7.4 の最小化尺度 | FALSE | 未解決という位置づけが誤り。任意の有限 L に対し一初期非終端 S、各 w∈L の規則 S→w、C_S={(ε,ε)} は strong frame presentation で ℓ=0。よって least ρ\|N\|ℓ=0、任意の核サイズに対して定数多項式で済む。型付きでも各受理型の列挙で同様。空文脈を禁じる必要はなく、尺度を正規化するのが局所修正。 | For finite languages, is the least $\rho\lvert N\rvert\max(\ell,1)$ polynomial in the least exemplar product $\rho\lvert N\rvert\max(\kappa,1)$? |
| 1646–1648 | singleton 最小値と unrestricted 最小値の区別 | OVERCLAIM | 上の退化を直した場合でも、4.10 は任意の一語核提示のサイズ M に対して frame product ≤2M² を示すだけ。全核提示の最小値が singleton で達成される保証はない。singleton に制限した最小値との比較と明示する必要がある。正規化した frame product も M≥1 なら ≤2M²、ρ=0 は自明。 | (yes when the exemplar minimum is restricted to singleton kernels, Proposition~\ref{prop:one-kernel}). |
| 1673–1678 | 結論：culminativity と片側性 | OVERCLAIM | 4.9 のフレーム下界の型の条件が消えている。「gap disappears」は全尺度・全観測者に読める。さらに $k=0,1$ の短い枠は複数の標識を含まないので「contain several marks」は一般形として不正確。 | With exactly one mark, long rules or frames are unavoidable without typing or with infinite positive fibres (Proposition~\ref{prop:culminative}); many of the short frames for $M_n$ use multiple marks. |

**尺度の修正について**：l.300–303 の表キャプションも frame size を $\rho\lvert N\rvert\max(\ell,1)$ に揃えるのが一貫的。掲載済みの上界は変わらず、4.10 の上界は正規化しても成立する（M≥1 なら B=2M≥2）。ここでの結論は product についてのみで、全規則・全枠を数える total length についての反転問題を解いたわけではない。

## P4 — 圧縮差分

| 行 | 主張・文 | 判定 | 根拠（一、二文） | 修正案（英文） |
|---|---|---|---|---|
| 153–155 | total length が規則を数える旨の削除 | OK | Def. l.585–590 は規則を明示的に数え、序論 l.208–209 も二つの尺度を区別する。内容は失われていない。 | — |
| 225–229 | agreement toy example の圧縮 | OK | 二つの例語は異なる型なので単一 typed kernel に共存できない。NP 全体を型付き一成分で命名できない、という直前の文脈から「together」削除は許容。 | — |
| 239–243 | 学習器の下界の要約 | UNCLEAR | Rec の所属条件と primal の固定パラメータは残る。dual は r≥2、untyped 又は s_U、収束時という条件が表1には残るが、単独の文では一般の typed dual に読める。データサイズ（符号化総長）の下界への弱化自体は正しい。 | For $M_n\in\Ccf s$, $\mathsf{Rec}_s$ needs exponential data, as do the fixed-parameter primal learner and, separately, the dual learners at convergence under the conditions of Table~\ref{tab:summary}. |
| 320–326 | ideal restriction・一語削除 | UNCLEAR | 「suitable ideals」だけでは初期記号が RHS に出ないこと、非初期の全枠が ideal を force することが伝わらない。削除条件の $RT^\circ\in L$ も暗黙になり、Lemma 4.5 の参照が消えた。後者は「deleting」が所属を含意すれば真だが、定理への橋を短く戻すべき。 | Frames survive ideal restriction under Proposition~\ref{prop:ideal}; deleting $RT^\circ\in L$ from finite $L$ forces $\rho\lvert N\rvert\max(\kappa,1)\ge\lvert R\rvert$ if $RT\in L$, $T\ne T^\circ$ and $yT\in L\Rightarrow yT^\circ\in L$ for all $y$ (Lemma~\ref{lem:one-word}, Theorem~\ref{thm:general-lower}). |
| 346–352 | 既知研究との差・長い語だけでは下界にならない | OK | 比較対象は列挙された先行研究に限定されている。L_n が M_n を含み、l.198–201 で短い核の上界が既に述べられるので削除された根拠は本文から回収できる。CEH の kernel の意味は P5。 | — |
| 590–593 | resp. を括弧に変更 | OK | untyped/typed の対応は文法的にも Definition の直後からも一意。 | — |
| 632–633 | typed learner の converse は not claimed | OK | not claimed は未証明・未主張を明確にし、命題本体には convergence⇒soundness のみ。M_n の収束は有限性、uniform learner は untyped の Fact 2 のみに依存する。 | — |
| 1060–1066 | 1/3 の最適性の留保の削除 | OK | 系は下界のみを表示し最適と述べていない。長い単一データの必要性が open という文も残る。 | — |
| 1070–1072 | 有限ターゲットでの両学習器の収束 | OK | 全語の出現後 D_i が固定される。reset が起これば全語を初期記号の終端規則で生成でき、以後 reset せず、検査集合も固定。起こらないなら既存の reset 集合と全 D_i の検査集合が固定される。削除された理由は l.450–472,600–625 から再構成可能。 | — |
| 1099 | 固定 r,k と指数下界 | OK | 固定 r,k と明記しており、k が増える場合に指数下界と主張していない。式 l.1080–1081 は残る。 | — |
| 1155–1163 | uniform learner・直接証明の圧縮 | GAP | Lemma 5.1 の適用言語は非空かつ ε を含まない。L から ε を除いた対象で作った SPP をそのまま relative to L のものとは断定できず、核を保った rule test の再確認が必要。ε 規則には新しい初期 A と核 {ε} が必要。$L\setminus\{\eps\}=\emptyset$ も別扱い。rank≤2 は保たれる。下記再構成で結論は成立。 | (apply the proof of Lemma~\ref{lem:rec-kernel} relative to $L$ to $L\setminus\{\eps\}$ if nonempty; add initial $A\to\eps$ with kernel $\{\eps\}$ if needed). |
| 1344–1347 | weak FCP 非単調性の説明の削除 | OK | 命題 6.4 の見出し、l.1339 の包含失敗、l.1316–1317、Theorem B と結論 l.1668 に明記。k=1 の留保も残る。 | — |
| 1679–1685 | capture condition と他の範囲の圧縮 | OK | 有限性と Eq.(4.1) の参照で Theorem 4.6 の仮定を正確に表している。一語削除条件は Lemma 4.5 と序論に残る。MCFG・categorial grammar の範囲の言い換えも同義。 | — |

**Remark 5.6 の再構成**：$L^+=L\setminus\{\eps\}$ とする（この記号はこの段落内のみ）。非空なら $L^+$ は同じ s で代入可能で characteristic sample K が存在。正の語 x について $\D_L(x)=\D_{L^+}(x)$、したがって (U) の閉包等式も relative to L で成立。(B),(L) は L 上でも Lemma 2.1 により成立する。各初期核 w は L の語なので初期成分は L の部分集合。必要なら初期 A→ε と核 {ε} を加えると、閉包は ε を含み空文脈の条件で L に含まれるため soundness が保たれる。$L^+=\emptyset$ なら ε のみの文法、または初期集合空の文法（L が空）でよい。rank は既存規則の2以下＋新規規則の0。空言語の正例提示の扱いは元の学習モデルの規約に従う。

## P5 — 引用と書誌

| 行 | 主張・文 | 判定 | 根拠（一、二文） | 修正案（英文） |
|---|---|---|---|---|
| 348–351 | CEH2010 Sec.7.2 の指数 kernel | OK | 原著 p.2740, §7.2 にその記述が実在。p.2721 の Def.22 の global kernel（CBFG 学習構成に十分な有限集合）の話であり、原稿のカテゴリ別最大核長 κ と同一ではない。原典はここで証明を与えていないので報告として引用するのが正確。 | CEH report exponential smallest learning kernels for some DFAs \citep[p.~2740]{ceh2010}. |
| 985–987 | CEH2010 Def.24 の量化と要件 | UNCLEAR | 原著 p.2721 は各 N の有限集合 K(N) について N⇒*k、N→a の a の収録、各導出語 w に対してある k の C(k)⊆C(w) を課し、言語クラスの定義で CNF を要求する。原稿の singleton SPP は導出可能性・CNF・終端規則条件を同じ形では要求しないので包含条件だけの類比に限定する。 | This uses the context inclusion in \citet[Def.~24, p.~2721]{ceh2010}, with one kernel word per nonterminal. |
| 1883–1887 | CEH2010 書誌 | OK | 出版社 PDF の表紙 p.2707 と一致：Alexander Clark, Rémi Eyraud, Amaury Habrard, Using Contextual Representations to Efficiently Learn Context-Free Languages, JMLR 11:2707–2744 (2010)。 | — |
| 987 | KY2017 Prop.2(i) | OK | 資料04 v3 の合本 pp.120–121（著者稿内 pp.4–5）に、$L_1=\{a^mcb^{2m}\}$ と $L_2=\{a^mdb^n:n\le m\le2n\}$ の和が strong 1-FKP かつ very weak FCP なしと明記。Prop.2(ii) ではなく (i) を指定すべき。 | — |


## P6 — 体裁

| 行 | 主張・文 | 判定 | 根拠（一、二文） | 修正案（英文） |
|---|---|---|---|---|
| 全 PDF | 頁数 | OK | 指定コミットの main.pdf の blob 25e3826d433fe294d7bcd643d46e66f278205357 を base64 取得し、PDF の圧縮オブジェクトを展開。root page tree /Count 24、/Type /Page 24、テキストストリーム24 を確認。 | — |
| 全 PDF | ?? と参照解決 | UNCHECKED | 全24テキストストリームで連続した literal ?? および octal 表現 \\077\\077 は検出されず、ソースの ref/eqref/pageref と cite 系の静的照合で欠落キー・重複ラベル0。ただし描画・文字コードを完全に復号した目視確認・ビルドログ確認は未実施。 | Check the rendered PDF and the final LaTeX log for unresolved references. |
| 919,965,1645 | 番号 4.9, 4.10, 7.4 | OK | ソースの section 共有 theorem カウンタを独立に数え、prop:culminative=4.9、prop:one-kernel=4.10、op:reverse=7.4。関連参照キーはすべて存在。実際の印刷字形は未確認。 | — |
| 1841–1842,2009–2011 | 参考文献の small | OK | 差分は thebibliography 全体を {\\small ...} で囲む。スコープは適切に閉じている。視覚的可読性・はみ出しは未確認。 | — |


## 投稿前の優先順
1. 7.4 と表1のフレーム尺度を正規化し、singleton に制限した最小値との比較であることを明記。
2. 4.9・4.10 の短い証明補足、序論／結論の型条件、5.6 の ε と relative to L を修復。
3. 24頁の再ビルドと目視・ログ確認。修正英文の最終行数は未計測。
