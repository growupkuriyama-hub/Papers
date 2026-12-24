# 記法マクロ（2026-12-21）

論文13の主な記号は、`main.tex` と `japanese/main_JP.tex` の冒頭（`\minideal` の直後の「Notation macros」の区画）で一度だけ定義したマクロで書いている。記号を変えるときは、両方のファイルのその行を同じように直せば、本文全体が変わる。

| マクロ | 現在の記号 | 意味 |
|---|---|---|
| `\minideal` | \(J_{\mathsf T}\) | 検査の半群の最小イデアル |
| `\taurule` | \(\tau_{\mathrm{rule}}\) | 規則の厚み |
| `\tauruleG` | \(\tau_{\mathrm{rule},G}\) | 空の産出を許す CFG 版の規則の厚み |
| `\tauNT` | \(\tau\) | 非終端記号の量（TCS #1・Y11 の厚み） |
| `\minlen` | \(\mu\) | 最短総産出長（\(\mu(A)\)、\(\mu(\pi)\)、節点の \(\mu(v)\)） |
| `\excess` | \(\delta\) | 規則の超過 |
| `\Wuse{\pi}` | \(L(G;\pi)\) | 規則を使う文の集合 |
| `\ctxlen{E}` | \(\lvert E\rvert_0\) | 文脈の文字数 |
| `\Promise{\holes}{s}` | \(\mathcal S_{\bar d}(s)\) | 対象クラス（約束） |
| `\Fcomm{s}` | \(\mathrm F_s\) | 可換なファイバーの条件 |
| `\disteq{L}{s}` | \(\equiv_{L,s}\) | 分布の同値 |
| `\allsim{s}` | \(\simeq_s\) | 二穴のすべての対象での同値 |
| `\Bnd{s}` | \(B_s\) | 有界言語 |
| `\Rtest{C}` | \(R_C\) | 正則検査の言語 |
| `\Tests` | \(\mathcal C\) | 検査の族 |
| `\cblock{s}` | \(c_s\) | 鳩の巣のブロック長 |
| `\per{L}` | \(\rho_L\) | 冪等元の周期 |
| `\idemexp{t}` | \(\varpi_t\) | 冪等元の指数 |
| `\Uone` | \(\mathsf U_1\) | 二元の半束 |
| `\Rec{s}` | \(\mathsf{Rec}_s\) | TCS #1 の作用素 |
| `\Nnt`, `\Hht`, `\Nann`, `\Nrec`, `\Mmk`, `\Npair`, `\Lred` | \(N_{\mathrm{nt}}\) など | 証明中の定数 |

もとからあったマクロ（`\holes`、`\M`、`\T`、`\D`、`\Sub`、`\B`、`\uu`、`\NT` など）もそのまま使える。

- 置き換えの前後で英日両版の PDF を作り、全ページの画像（40 dpi）と本文テキストが一致することを確かめた。見た目は変わっていない。
- 添字つきの記号は引数をとるマクロにしたので、記号の文字だけを変えても添字はそのまま残る。
- 置き換えていないもの：\(L(G)\)、\(L_G(A)\)、\(d_A\)、\(r_G\) など標準的な記号と、一度しか出ない局所的な記号。
