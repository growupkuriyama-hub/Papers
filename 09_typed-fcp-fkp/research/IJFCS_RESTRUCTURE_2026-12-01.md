# 論文 09：IJFCS 向けの組み替え（2026-12-01）

## 決定

- 投稿先を JoLLI から **International Journal of Foundations of Computer Science（IJFCS）** に変更する（著者の指示、2026-12-01）。
- 論文の位置づけを「統語範疇の命名法の比較（言語学寄り）」から「文脈表示と核表示の記述の簡潔さ（descriptional complexity / succinctness）」に変える。
- 理由（同日の Claude の評価）：JoLLI 版の総合評価は 72/100。正しさは高い（Lean 検証済み）が、雑誌との合致と書き方で減点。中身は記述の簡潔さの結果であり、この分野の会議 DCFS の拡張版は IJFCS・JALC・TCS・I&C の特集号に載ってきた。論文 #1 は TCS なので、博士論文の業績としても雑誌が分かれる。

## 組み替えの基準版

- 元：`main.tex` @ db41d9d（JoLLI 版、25 頁）
- 新：同じパス `main.tex`（IJFCS 版、25 頁、pdfLaTeX で未定義参照なし）

## 変えたこと

1. **題名**：*Context versus Kernel Presentations of Context-Free Languages: Succinctness Gaps and Finite Observation*
2. **Abstract とキーワード**：簡潔さの枠組みで書き直し。尺度（|N|, ρ, ℓ/κ、積の大きさ、総長）を冒頭で明示。
3. **導入を全面的に書き直し**
   - 尺度の段落を新設し、「積の大きさは生成規則の数を数えない」ことを最初に断る。
   - 主定理を A〜D に並べ替え：
     - **新 Theorem A**＝一般の核下界（Lemma one-word ＋ Theorem general-lower ＋ Theorem general-gap の証明）。旧版にはない、一般形の主定理。
     - **新 Theorem B**＝旧 Theorem A（M_n の積の大きさ）
     - **新 Theorem C**＝旧 Theorem C（総長と観測子）
     - **新 Theorem D**＝旧 Theorem B（観測子の細分化）
   - 観測子なし・総長では両側とも 2^{n/2} 以上、既知の最良は文脈 Θ(n2^n)、核 3·2^n+O(n²) と正面から書き、Open Problem 9.1 に結びつけた（前回の評価で「最大の弱点」とした点への対応）。
   - 関連研究に記述の簡潔さの文献を追加：Meyer–Fischer 1971、Holzer–Kutrib 2011、Filmus 2011（IPL 111(18):895–898）。Filmus との違い（文法ではなく証拠語の長さを抑える、文法の大きさによらない）を1文で明記。
   - 言語学の動機づけは1文（Hyman 2006）に縮小。玩具例 ex:toy、Fries・Bod・Bybee・Selkirk・Nespor–Vogel・Kuno・Kishimoto・Marcus・Harris・Kanazawa 1998 の引用を削除。
4. **節の順序**（証明本文は一字一句そのまま移動）

   | 新しい節 | 中身 | 旧版での位置 |
   |---|---|---|
   | 2 Preliminaries | 閉包・SPP・型付け、**族 L_n と Lemma nodes** | §2、§4 冒頭 |
   | 3 Typed closures | 型付き閉包、Def presentation、Lemma reduction | §3（学習器の命題を除く） |
   | 4 A general lower bound for kernel presentations | capture、one-word、general-lower、deletion、one-kernel | §4 中盤 |
   | 5 Upper bounds and contrasts | deletion-upper、untyped-frames、タイト性、**新 Remark Hn-total**、Ln-sU、culminative | §4 前半・後半 |
   | 6 Total length and the role of the observer | ideal、mark-total、general-gap、frame-total、flat | §6 後半 |
   | 7 Consequences for learning algorithms | 学習器の定義、prop:learners、Rec_s、primal、dual、Alg. 3 | §2 の段落、§3、§5 |
   | 8 Refining the observer | duality、strictness、weak-not-preserved | §6 前半 |
   | 9 Open problems | frame-exponent、reverse を先頭に | §7 |
   | 10 Conclusion | 簡潔さの観点で書き直し | §8 |

5. **用語**：本文の frame / exemplar を context / kernel に統一（ラベル名は変えない。`prop:untyped-frames` などはそのまま）。
6. **∼_s-置換可能性と C^cf_s の定義**：導入から §7「Learning from positive data」の冒頭に移動（Gold 1967 の引用もそこへ）。

## 変えていないこと（照合済み）

- 旧版の定理・補題・命題・系・定義・例・注意・未解決問題・証明の環境 76 個のうち、71 個は語の置き換え（frame→context 等）を除いて完全一致。
- 違いのある 5 個はすべて意図したもの：ex:toy（削除）、Fact ky（学習器の節への参照を追加）、Def presentation（frame/exemplar の別名を削除）、prop:learners（「Section 2 の」→「above」）、op:reverse（語の置き換えのみ）。
- **訂正（Astra 査読 I17、2026-12-01）**：上の照合のあとで rem:uniform-known（Remark 7.7）も変更した（末尾の「(Section~\ref{sec:intro})」を削除）。数学の内容は変わらない。したがって既存の環境で違うのは 6 個。
- 証明本文の変更は 0。ラベルは ex:toy と sec:deletion を除いてすべて残る（新規：sec:lower、sec:upper、sec:total、rem:Hn-total）。Lean の形式化はラベルで対応するので、番号の変化は影響しない。

## 新しく加えた主張（Lean 未検証）

- **Remark 5.3（rem:Hn-total）**：H_n の未型付き核表示の総長は 3·2^n+O(n²)。核語の寄与は ∑_{i<n}(|w*_i|+1)+∑_{i=1}^{n}(|u_i|+1)=3·2^n+n²+2n−3。n=2..11 で実際の語から数えて一致を確認（Python）。生成規則の寄与は 5(6n−4) 以下。
- **新 Theorem A の総長の部分**は、Theorem general-gap の**証明**（Prop mark-total の議論）から出る。general-gap の**主張**は余分な仮定（観測子のイデアル等）を含むので、主張だけからは直接出ない。→ 残作業 2。

## 残作業

1. World Scientific の IJFCS 用クラス（ws-ijfcs）への移行と、文献の並べ替え（いまは新規 3 件が末尾）。
2. 新 Theorem A の総長の部分を独立した系（例：「Corollary：一語削除の核表示の総長 ≥ 2√|R|」）として切り出し、Lean に追加する。
3. Remark Hn-total の Lean 化（算術のみ）。
4. 日本語版 `japanese/main_JP.tex` の追随（いまは JoLLI 版のまま）。
5. 「Statements and Declarations」の書式を IJFCS の投稿規程に合わせる。
6. 新しい導入・Abstract の独立査読（ChatGPT／Astra）。特に新 Theorem A の述べ方、尺度の段落、関連研究での Filmus の位置づけ。
7. 頁数の調整（いま 25 頁）。

## 2026-12-01 の評価（参考）

JoLLI 版に対する Claude の評価：正しさ 95、新規性 65、重要性 60、書き方 60、雑誌との合致 70、総合 72。IJFCS 向けの組み替え後は、雑誌との合致 85 前後、総合 78〜80 を見込む。

## 追記：圧縮（2026-12-01 夕方、著者の指示）

- 主題を簡潔さに絞るため、§8 の真の包含の証人（旧 Prop 8.2・8.3）、弱 FCP が単調でないこと（旧 Prop 8.4）と付録 A、Remark 7.7、未解決問題 9.3・9.4、導入の Theorem D を削除。包含関係（Prop 8.1）は残し、導入では主定理でなく一段落で述べる。
- 26 頁 → 22 頁。残した定理・証明などの環境 68 個は、削る前（0fab545）と一字一句同じ。
- 削った内容は原文のまま `archive/2026-12-01_ijfcs_cut/` に退避。これまでに本文から外したもの・載せていない発見の一覧は `archive/README.md`。
- 番号の対応表 `research/NUMBERING_2026-12-01.md` を圧縮後の版で作り直した。
