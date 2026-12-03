# 論文 09：本文に載せない内容の退避（2026-12-01 作成）

IJFCS 版（題 *Context versus Kernel Presentations of Context-Free Languages*）に載せないもの、本文から外したものを、ここに集める。数学として誤りだから外したものは**ない**（誤りを直した記録は `research/REVIEW_RESPONSE_*.md`）。外した理由は、主題（表示の大きさ・簡潔さ）から外れる、既知の結果の言い換え、言語学向けの枠組み、のいずれか。

番号は、断りがなければ JoLLI 版（main の `db41d9d`）の番号。現行の番号との対応は `research/NUMBERING_2026-12-01.md`。

## 1. 2026-12-01 の圧縮で削ったもの → `2026-12-01_ijfcs_cut/cut_fragments.tex`

削る前の版：main の `0fab545`。LaTeX を原文のまま保存した（8 断片）。

| 内容 | 番号（JoLLI 版） | 状態 | 削った理由 |
|---|---|---|---|
| 観測は文脈を助ける：$\{a^mcb^{2m}\}\cup\{a^mdb^n:n\le m\le2n\}$ は $h_{\{c\}}$ 型付きで強 1-FCP、型なし・$s_0$ では very weak FCP もない | Prop 6.2（`prop:strict-context`） | 証明済み、Lean 形式化済み（3b9d5c0）、査読複数回 | 言語クラスの話で大きさの話ではない |
| 観測は核を損なう：$L_K$ は $s_0$ 型付きで強 1-FKP、$h_{\{y,z\}}$ 型付きではどの $k$ でも very weak FKP なし | Prop 6.3（`prop:strict-kernel`） | 同上 | 同上 |
| 弱 FCP は細分化で単調でない：$L^+=L'\cup L_1^@$ は型なし・$s_0$ で弱 2-FCP、$h_{\{@\}}$ ではどの $k$ でも型付き弱 FCP なし | Prop 6.4（`prop:weak-not-preserved`）、付録 A の証明と表 | 同上（KY2017 の Lemma 8・12・13 の証明に依存） | 同上。付録だけで約 2 頁 |
| すべての固定観測子に一つの primal learner（$\bigcup_s\mathcal C^{\rm cf}_s$ は $\mathrm{Primal}_{2,1}$ で MQ 同定可能） | Remark 5.6（`rem:uniform-known`） | 既知（#1 の Prop 9.7 ＋ Yoshinaka 2015 ＋ KY2017 Thm 6） | 既知の結果の言い換え |
| 未解決問題：弱 1-FCP の単調性 | OP 7.1（`op:weak-fcp`） | OPEN（$k\ge2$ は上の Prop 6.4 で否定的に解決） | Prop 6.4 と一緒に外した |
| 未解決問題：頑健な分離 $\mathrm{FCP_{vw}}[s]\ne\mathrm{FCP_w}[s]$ | OP 7.2（`op:robust`） | OPEN | クラスの話 |
| 導入の主定理（観測子の細分化、IJFCS 版の Theorem D） | JoLLI 版 Theorem B | 上の命題のまとめ | 包含関係だけ現行の Prop 8.1 と導入の一段落に残した |
| 文献 Ogden 1968 | — | — | 付録でだけ使っていた |

**再利用の案**：上の 3 命題と未解決問題 2 つは、「有限半群の観測子による型付き FCP/FKP のクラスと細分化」という短い論文として独立させられる。証明と Lean の形式化は済んでいる。

## 2. 2026-12-01 の組み替え（JoLLI → IJFCS）で外したもの → `2026-12-01_jolli_framing/jolli_intro_conclusion.tex`

JoLLI 版の導入と結論を原文のまま保存した。版全体は `db41d9d` の `main.tex`（日本語版は同じ commit の `japanese/main_JP.tex`）。

- 玩具例 `ex:toy`（数の一致のある小さな英語の断片で、枠と見本の違いと型付きの枠を示す。`tools/check_toy_example.py`）
- 言語学の動機づけ：枠＝構造主義の試験枠（Fries 1952）、見本＝事例基盤・用例基盤モデル（Bod 2006、Bybee 2006）。$M_n$ の「少なくとも一つ」の条件を、強勢の義務性（Hyman 2006）、厳格階層仮説（Selkirk 1984、Nespor–Vogel 1986）、日本語の主格の要求（Kishimoto 2010、Kuno 1973）になぞらえた段落。経緯は `research/LINGUISTIC_MOTIVATION_2026-11-27.md`、出典の照合は `research/LINGUISTIC_SOURCES_CHECK_2026-11-28.md`
- 負の証拠の乏しさ（Marcus 1993）、Harris 1954、範疇文法（Kanazawa 1998）への言及
- 現行版に残したのは、強勢の義務性・頂点性（Hyman 2006）への一文だけ

## 3. それ以前に本文から外したもの（git の履歴にある）

| 内容 | 外した日 | 理由・行き先 |
|---|---|---|
| 主定理を再掲した Theorem 4.8（`thm:gap`） | 2026-11-27 | 定理 A の再掲で重複（`research/LEDGER.md`） |
| 型付き文脈集合が KY2023 の拡張正則閉包に入るという注意（`rem:exreg`） | 2026-11-27 | 導入の一文に縮めた。パラメータの対応は未照合 |
| Python のジェネレータ関数で許可条件を動機づける段落 | 2026-11-26 に追加、11-27 に削除 | 議論の但し書きだけ残した（`PAPER.yaml` の presentation 欄） |
| 中国語（Mandarin）の類例 | 2026-11-27 | 削除（同上） |
| 旧 命題 3.3（KY Prop 1 の型付き版） | 2026-11-25 | 命題 6.1(a) の証明に組み込み（`research/LEDGER.md` の番号変更の節） |
| 旧 系 5.7 と注意 5.8 | 2026-11-25 | 注意 5.7 にまとめた |
| 旧 系 6.5 | 2026-11-25 | 本文の一文に |

## 4. 論文に載せていない発見・部分結果

| 内容 | 状態 | 記録 |
|---|---|---|
| 逆向きの隔たりの一般の上界：分布の半径 $\mu$ を使うと、核の個数によらず文脈の長さ $\ell\le(\lvert N\rvert-1)\rho\max(\kappa,\mu)$、逆に $\kappa\le\mu$ | 探索記録での証明（独立査読は R1/R1+ のみ） | `research/REVERSE_GAP_EXPLORATION_2026-11-30.md` の §8 |
| 予想 R の最初の形 R1（R1+ に置き換えて本文の Prop 4.10、現行 4.6 に） | R1+ が本文に | 同上、`research/REVIEW_RESPONSE_2026-11-30_R1.md` |
| 型なし very weak FCP の文法での $M_n$ の文脈の長さ・大きさの指数下界（`op:Mn-context`） | OPEN。部分結果：ζ 節点を丸ごと含む構成素は巨大 | `research/LEDGER.md` |
| 混合核＋型の濾過による primal の変種は $\mathrm{FKP_{vw}}$ を真に広げるか | OPEN | 同上 |
| $\bigcup_s\mathcal C^{\rm cf}_s\subseteq\mathrm{FCP_{vw}}$ か、MCFG への拡張 | OPEN | 同上 |
| $\mathrm{Primal}_{2,1}$ の特徴データを型付きの厚さで抑えられるか | 未着手 | 同上「次の作業」5 |
| 2026-11-26 の自己査読（v2）で、当時の Remark 5.3 の問いを $n=3$ で否定的に解決 | 計算による | `tools/check_rec_samples.py`、`research/external_review_2026-11-26_tcs1_lens_v2/` |
| 型付けで KY Thm 9/14 の分離の証拠が崩れること（Lemma 7/13 の論法が通らない） | 部分的（型付き weak FCP が成り立つかは未確認） | `research/LEDGER.md`「途中で否定された案」4 |
| 途中で否定された案 1〜5（$L=\{a^izb^i\}\cup\{a^mb^n:m\ne n\}$ が強 1-FKP、型付き dual で多項式データ、など） | REFUTED／KNOWN | 同上（再探索しないための記録） |

## 戻すとき

`cut_fragments.tex` の断片は、削る前の `0fab545` の位置にそのまま戻せば元どおりになる（ラベルは変えていない）。戻す場合は、導入の Theorem D と関連研究・結論の文も `0fab545` から戻すこと。

- [`2026-12-03_length_cut/`](2026-12-03_length_cut/)：分量の圧縮（§7・§8・例 6.9・命題 5.5 の証明・細かな注意）。圧縮の前の英日の原稿と、短くした箇所の一覧
