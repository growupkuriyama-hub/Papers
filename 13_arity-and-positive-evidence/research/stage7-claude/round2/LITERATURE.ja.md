# Stage 7 Round 2 — 原典照合

取得元：private `growupkuriyama-hub/Research-Library`（HEAD `95d76690e65165b90a8fd01f78b6f7229805f5df`、部分チェックアウト）。前回の研究パックも併用。第三者PDF・長い原文はコミットしていない。「本文照合」は該当頁を読んだもの。

| 文献（REF） | 読んだ箇所 | 仮定と本稿との対応 | 橋渡し | 採否 |
|---|---|---|---|---|
| Straubing, Finite semigroup varieties of the form V∗D, JPAA 36 (1985) 53–94（REF-07-11） | §1 pp.53–55、§3 Thm 3.1 p.62、§4.1 (α,k) と Prop 4.1–4.2 pp.65–67、Thm 4.3 pp.67–68、§10 Prop 10.1・Thm 10.2 pp.91–93 — **本文照合** | 付録B の「局所群で決まる」は `(α,k)` 型の合同（ただし短語の閾値が `2k`）。`LG=G∗LI` は Thm 10.2 | 短語閾値を `2k` にずらす二行の補題（`PROOFS.ja.md` §1） | **採用推奨**（B1） |
| Seki–Matsumura–Fujii–Kasami, On multiple context-free grammars, TCS 88 (1991) 191–229（REF-03-01） | 導入 p.192、Thm 3.7・3.8・3.9 とその後の注 pp.202–204 — **本文照合** | m-MCFL は置換で閉じた full AFL、半線形（VWJ による） | `E_i` を `h^{-1}(L_i)∩a_1^*⋯a_b^*` の Parikh 像と見る一行。逆準同型の有効な構成は同論文に明示なし | **保留**（B2） |
| Vijay-Shanker–Weir–Joshi 1987（REF-03-22） | §4.2 p.108 — **本文照合** | LCFRS の規則を `A→A_1⋯A_nu_p` に替えた文字同値CFG | 既に本文で引用。B2 では引用の役割が明確になる | B2 で使用 |
| Ginsburg–Spanier, Bounded ALGOL-like languages, TAMS 113 (1964)（REF-14-07） | Lemma 2.6 p.340 — **本文照合** | CFLについて、`w_1^*⋯w_n^*` の定義可能部分集合の指数集合は定義可能 | 本稿は「同様の発想」として引用するだけで、MCFLには直接使えない | B2 採用時は不要になる |
| Yoshinaka, A general perspective on distributionally learnable classes, MoL 2015（REF-02-04） | pp.90–93（Thm 1、SubstP・SubstD の定義、Lemma 2・3、`D_*`、Thm 2–3）— **本文照合** | 本稿 `prop:sorted` は SubstP・名前・型・変換 `c`・費用を加えたもの | 零項規則 `X→x_X` を加えれば `D_*` は一致するが、SubstP のリンク形と `c` の橋渡しが現行証明と同程度 | 置換しない |
| Incitti, The growth function of context-free languages, TCS 255 (2001)（REF-14-06） | 取得のみ・**未読** | CFL の増大度。`≃_s` の類は言語ではないので無関係と判断（F10） | — | 不使用 |
| Tilson 1987（REF-06-02） | 取得のみ・**未読** | 遅延定理 | B1 は Straubing で足りる | 不使用 |
| Almeida–Margolis–Steinberg–Volkov 2009（REF-05-09） | 取得のみ・**未読**（本稿既引用の Lemma 2.2・Prop 2.3 は今回再照合していない） | — | — | 現行維持 |

## 研究パック（前回から）

ORW、Mengel–Vinall-Smeeth、Pin は前回照合済み。今回の第3–4節の研究では新たに使っていない。

## 取得できなかったもの

博士論文統合プロジェクトの Reader01〜19 そのもの（本セッションには接続なし）。Research-Library 内の対応文献で代替した。
