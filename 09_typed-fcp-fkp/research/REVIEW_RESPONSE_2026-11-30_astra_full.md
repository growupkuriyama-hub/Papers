# Astra の全体査読（2026-11-30、`c906c51`）への対応

査読：[`external_review_2026-11-30_astra_full/`](external_review_2026-11-30_astra_full/)（S1〜S11、`SUMMARY.md`、`findings.csv`）。依頼文は同じフォルダの `PROMPT.md`。

**総合判定：局所修正のみで投稿可。** 定理 A〜C、命題 4.9・4.10、定理 6.11 に反例なし、証明は再構成された。H01〜H16（同日の ChatGPT 査読）の修正は保持されていると確認された。模擬査読は文法推論側 Minor、言語学側 Major、1 回目の判定の見積もりはデスクリジェクト 15%、査読後 Reject 12%、Major 43%、Minor 28%、Accept 2%。

## 対応（英日とも）

| ID | 判定 | 内容 | 対応 |
|---|---|---|---|
| N02 | FALSE | 命題 3.5 の証明の「$\Sub(L_*)=\bigcup_j\mathcal E_j$、$\Con(L_*)=\bigcup_jJ_j$」は、一つの学習器で両方は成り立たない（双対学習器は $\mathcal E$、主学習器は $J$ だけを毎段階計算し直す。$L=a^+$ で反例） | 学習器ごとに分けた：双対学習器では $\mathcal E_j$ が毎段階計算し直されるので $C\Lc\subseteq\bigcup_j\mathcal E_j$、主学習器では同様に $K\R\subseteq\bigcup_jJ_j$。証明に要るのはそれぞれ片側だけで、結論は不変 |
| N01 | GAP | 命題 5.5 の後の Kanazawa の Algorithm 3 の段落：正規化した原子が長さ $(n+1)^2$ 以下の一つの語に共に現れる理由がない（旧 K01 と同じ論点） | 理由を一句で：文字の順序で $\Lce$ が $\Lfl$ より前なら $u_n$、そうでなければ左端の道が二分岐で高さ $h$ の右の兄弟が $u_{h-1}$ の語（長さ $1+\sum_{h=1}^n(2h+1)=(n+1)^2$） |
| N06 | MISCITED | 序論の FCP・FKP の等式の定義は Yoshinaka 2011・Clark–Yoshinaka 2016 では分布の一致で、等式そのものは KY2017 の strong 版 | 「(the strong versions of KY2017; cf. …)」に |
| N08 | OVERCLAIM | 「これまでの比較は定性的」：Yoshinaka 2012 は証人の個数を比べている | 「expressivity or numbers of witnesses … none bounds the lengths of two presentations of one language」に |
| N07 | UNCLEAR | CEH2010 Sec. 7.2 の kernel は CBFG の構成全体の核で、本稿の $\kappa$ ではない | 「a smallest kernel of a CBFG」に |
| N03 | UNCLEAR | 序論「Without the deletion there is no gap」：$L_n$ も $s_U$ のもとでは指数の核を要する | 「no untyped gap」に |
| N04 | UNCLEAR | 結論の因果：「短い枠の多くが標識を複数含む」では別の枠を排除できない。命題 4.9 の実際の理由は最短の語が指数的に長いこと | 「as even the shortest word is exponentially long (Prop 4.9); the short frames $(\Lce^k,\Rce^k)$, $k\ge2$, contain several marks, as multiple nominatives do」に |
| N05 | OVERCLAIM | 交差依存を無条件に文脈自由の外とした | 「We do not treat discontinuous constituents … or cross-serial dependencies」に |
| N09 | minor | 序論で $w^*_{n-1}$ を定義前に使用 | 「the unmarked structure of depth $n-1$」に |
| S10 | 記法 | 命題 4.10 の証明で $\tau$ を部分木のラベルに使い、型付けの $\tau$ と衝突 | $A$ に変更 |

24 頁に収めるため、段落末の短い行を 4 か所詰めた（定理 C(ii) の「without an observer」を「untyped」、§2 の SPP の例の最後の文、§4 冒頭の一文、補題 5.1 の証明の最後の句）。定理・証明の内容の変更は N02（証明の文の量化の訂正）と N01（理由の追加）だけ。英語版 24 頁、参照の未解決なし。

S10 の他の読みやすさの指摘（「nor with exactly one mark」の長い文、命題 4.9 (b) の $\nu$ の添字、Algorithm 3 の段落の詰め込み）は、頁の余裕がないため今回は見送る。
