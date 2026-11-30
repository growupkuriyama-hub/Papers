# ChatGPT の独立査読（命題 4.9・4.10 と 11-30 の圧縮）への対応

査読：[`external_review_2026-11-30_chatgpt_P410/`](external_review_2026-11-30_chatgpt_P410/)（`review.md`、`findings.csv`、依頼文 `PROMPT.md`）。対象 `6dff739`、比較元 `ecee7cb`。

判定は「修正が必要」。命題 4.9・4.10 そのものへの反例はなく、証明は局所的な補足で閉じる。最も重い指摘は H09：未解決問題 7.4 の枠の尺度 $\rho|N|\ell$ は、有限言語ならどれも列挙の文法と文脈 $(\eps,\eps)$ で $\ell=0$ となり 0 に退化する（**正しい指摘**。Claude の見落とし）。

## 対応（英日とも）

| ID | 判定 | 内容 | 対応 |
|---|---|---|---|
| H09 | FALSE | 未解決問題 7.4 の $\min\rho|N|\ell$ は 0 に退化し、問いが自明 | 枠の大きさを $\rho|N|\max(\ell,1)$ に正規化（未解決問題 7.4、命題 4.10 の主張、表 1 の注記）。命題 4.10 の上界は正規化後も成り立つ（$\rho|N|\ge1$ なら $B\ge2$） |
| H10 | OVERCLAIM | 命題 4.10 は一語の核の提示からの変換で、見本の最小が多語の核で達成される場合は答えない | 「見本の提示を一語の核に限れば肯定」に |
| H01 | GAP | $|p'|$ の数え方の端の場合 | 「$p'$ は $p$ の最後の文字への道の上の節点の子ごとに一つ、長さ $\le\max(\kappa,1)$ の断片からなり、その数は $|N|\rho$ 以下（$p$ が語全体なら $p'=k_S$）」。$p=\eps$ は自明 |
| H02 | GAP | $q$ の側で導出木を取り直すこと | 「$p'tq$ の最小の木で」と明記 |
| H03・H15 | UNCLEAR | CEH2010 との関係：包含だけでは置換後が $L$ に入らない。Def. 24 は導出可能性と CNF を課す | 「置き換えは Def. 24 の文脈の包含を、非終端記号ごとに核の語一つで用いる」に限定 |
| H04 | UNCLEAR | 何が偽か、Prop. 2 の (i) | 「無限言語では結論が成り立たないことがある（KY2017 Prop. 2(i)）」 |
| H05 | GAP | 命題 4.9(a)：「子の収量がすべて空」の節点は終端の子を持つと選べない。ファイバーが無限という仮定の使いどころ | 「収量が空でない最も深い非終端記号の節点」に。$C_B\ne\emptyset$ の理由として「$F_{\tau(B)}$（型なしなら $\Gamma^*$）は無限」を明記 |
| H06 | GAP | 命題 4.9(b)：$f\ge1$ の矛盾の理由と $f=0$ の場合 | 「その括弧の他の項は $p$、$q$ にある」「$f=0$ なら兄弟の項のために穴には項が一つ」を追加 |
| H07 | OVERCLAIM | 序論：ちょうど一つの標識で隔たりがないのは型なし（または無限ファイバー）の場合 | 「untyped frames need $\rho+\ell\ge\ldots$」に |
| H08 | UNCLEAR | 序論：逆転しないのは有限言語・一語の核・大きさの尺度について | 「For finite languages and one-word kernels the gap cannot be reversed in size」 |
| H11 | OVERCLAIM | 結論：型の条件と「短い枠はすべて複数の標識」 | 「the untyped gap disappears」「most short frames」、片側性にも「有限言語」 |
| H12 | UNCLEAR | 段落 Learning：双対学習器の条件 | 「at convergence ($r\ge2$, untyped or $s_U$; Table 1)」 |
| H13 | UNCLEAR | 一般形の段落：$RT^\circ\in L$ と補題 4.5 の参照 | 両方を戻した（イデアルの条件は命題 6.5 の参照に任せる） |
| H14 | GAP | 注意 5.6 の直接の論法の圧縮で「$L$ に相対的に」と空の場合が落ちた | 「the proof of Lemma 5.1, relative to $L$, for $L\setminus\{\eps\}$ if nonempty, with an initial $A\to\eps$ and kernel $\{\eps\}$ if $\eps\in L$」に戻した（日本語版はもともとこの形） |
| H16 | UNCHECKED | ?? と参照の未解決 | ビルドのログで undefined 0 件、24 頁を確認 |

P5 の Sec. 7.2 の引用（l.348–351）は OK と判定された。査読は「Def. 22 の大域的な核で、本稿の $\kappa$ とは別物」と注意しているが、原稿は「a smallest kernel」とだけ書いており、$\kappa$ との同一視はしていないので変更しない。

英語版 24 頁のまま（参照の未解決なし）。定理の主張の変更は、命題 4.10 と未解決問題 7.4 の枠の尺度の正規化だけ。
