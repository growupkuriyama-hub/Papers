# Astra の IJFCS 版査読（2026-12-01）への対応

- 査読：`external_review_2026-12-01_ijfcs/`（節別報告、`FINDINGS.csv`、統合報告 `REPORT_integrated.md`）。対象は 281a216 の `main.tex`。判定 Major Revision、総合 79/100、FALSE 0・GAP 2・OVERCLAIM 5・MISSING-REF 1・MINOR 12。
- 対応した版：この文書と同じ commit の `main.tex`（pdfLaTeX で未定義参照なし、26 頁）。
- 281a216 と比べて変わった定理・証明の環境は 4 個だけ：Theorem 4.3 の証明（I02 の1文）、Prop 5.1 の証明（I16 の1文）、Remark 5.3（I04）、付録の証明（綴りのみ）。新設は Corollary 4.4（I01）。ほかの 72 個は一字一句同じ。

| ID | 分類 | 対応 |
|---|---|---|
| I01 | GAP | **Corollary 4.4（cor:capture-total）を新設。** 一般の一語削除について、核表示の総長 ≥ 2√\|R\|。型付きは Lemma 3.5 で未型付きに帰着、R=ε・T=ε の場合、空でない核集合の存在（有限言語・空でないアルファベットで ∅^{▷◁}=∅）を証明に含めた。Theorem A の根拠をこの系に変更。Prop 6.3・Theorem 6.4 の証明は Lean の形式化と対応させるため変えず、「この系の例である」と1文を追加。Lean への追加は未了（下の残作業） |
| I02 | MINOR | Theorem 4.3 の T=ε の場合に「ρ,\|N\|≥1」を追加。系の証明では「at least one kernel set is nonempty」と書いた |
| I03 | MINOR | 表を2つに分割（表1：表示の大きさ、表2：学習器）。L_n の O(n²) が両尺度で成り立つことを注記、「any observer」行の L_n 側を「under s_U」と明記、M_n 側を「product size と total length の両方」に。表2の見出しで「特定の学習器についての下界」と限定 |
| I04 | MINOR | Remark 5.3 に規則の寄与 28n−22 と総長の厳密値 3·2^n+n²+30n−25 を記入、「一つの構成の値で最適値ではない」と明記、最適値を Ω(2^{n/2})・O(2^n) と表現。算術は手元で再確認 |
| I05 | OVERCLAIM | 尺度の段落を書き直し：再構成と固定パラメータの primal learner の出力は積の大きさがデータ長の多項式で抑えられるので、最小の積の大きさの下界がこれらの学習器のデータ下界を与える、という向きに |
| I06 | OVERCLAIM | 結論の第1段落を書き直し：一般形は \|R\| についての線形・平方根の下界で、指数になるのは \|R\| が指数的に伸びる族、文脈側の上界には元の言語の小さい文脈表示とイデアルの仮定（Theorem 6.4）が要る |
| I07 | OVERCLAIM | Abstract を「一つの引用事実と新しく加えた二つの主張を除き Lean で形式化」に。導入の Formal verification も Corollary 4.4 と Remark 5.3 が未形式化と明記。I17 の記録も修正 |
| I08 | OVERCLAIM | Abstract に「観測子なしでは両側とも総長の指数下界があり、最適値が多項式倍を超えて違うかは未解決」を明記。「tight up to O(n)」は Abstract から外した（本文では核の積の大きさに限定済み） |
| I09 | MINOR | 尺度の段落に、総長は固定アルファベット上の記号数でビット長ではないこと、観測子と型は数えないので観測子つきの比較は固定観測子ごとであること、非終端の名前を2進で書いても対数倍で多項式と指数の分離は変わらないことを追加 |
| I10 | MINOR | Theorem D を「各 k に対し、二元指示型付け h で、文脈側・核側それぞれ（別の証人で）真の包含になるものが存在する」に。弱 1-FCP が未解決であることも明記 |
| I11 | OVERCLAIM | Filmus との対比を「CFG 自身の大きさではなく、CFG と明示的な証人の共同の費用」に限定。M_n には生成規則 O(n) 個・長さ ≤4 の CFG があり、列挙文法の核語は長さ 2n+1 なので、単独の量は大きくなくてよいが積と総長は大きい、と明記 |
| I12 | MISSING-REF | 書誌をウェブで確認して3件追加：Bucher–Maurer–Culik II–Wotschke（TCS 14(3), 1981）、Hetzl–Wolfsteiner（TCS 798, 2019）、Charikar ほか（IEEE TIT 51(7), 2005）。**Bucher らの論文の著者は4人で、査読報告は Culik II を落としていた。** Ellul ほか（JALC 2005）と Wolfsteiner の博士論文は今回は加えていない。CEH2010 は「別の形式体系（CBFG）」と明記し、「none bounds …」を「none of these …」に限定 |
| I13 | MINOR | 導入の Learning の段落に ∼_s-置換可能性の一言説明と §7 への参照を追加。表2の見出しでも §7 を参照 |
| I14 | MINOR | capture の説明を「R は yT ∈ L′ かつ yT° ∉ L′ となる唯一の y」に。§6 冒頭の「観測子が必要」を「M_n の多項式総長の文脈表示には、ある種の印付き・印なしの項を分ける観測子が要る」に限定。§4 冒頭は系の追加で内容と一致 |
| I15 | MINOR | 「finite nonempty alphabet」に変更。系の証明で非空性を使う箇所を明示 |
| I16 | MINOR | Prop 5.1(a) の証明に、補助の開始記号 S_0 には E_n と同じ核 {u_n} と文脈 (ε,ε) を割り当てる旨を追加 |
| I17 | MINOR | `IJFCS_RESTRUCTURE_2026-12-01.md` の「違う5個」の記述を訂正（rem:uniform-known の参照の削除を追記） |
| I18 | MINOR | Abstract を 195 語、引用なし、別行立ての数式なしに書き直し |
| I19 | MINOR | **一部対応**：表を2つに分けて幅を約 12.3 cm に、米国式綴りに統一（characterize・stabilize・normalization・formalized・behavior・Organization）、文献をアルファベット順に。ws-ijfcs クラスへの移行、番号式引用、running head、ORCID は未了 |
| I20 | GAP | **一部対応**：Data and code availability に Lean のツールチェーン（leanprover/lean4:v4.31.0-rc1）、`lake build`、`PAPER09_COVERAGE.md`、新設の番号対応表 `NUMBERING_2026-12-01.md` を記載。AI の申告に「AI による査読は査読の代わりではない」を追加。World Scientific の AI 方針と IJFCS 投稿規程の確認は**著者の作業**（編集部への確認を含む） |

## 残作業

1. Corollary 4.4 と Remark 5.3 の Lean 化（`kuriyama-mathlib/bootstrap`）。Corollary 4.4 は Prop 6.3・Theorem 6.4 の形式化済みの証明の一部を切り出すだけ。
2. ws-ijfcs クラスへの移行（番号式引用、running head「Context and Kernel Presentations」、ORCID、付録の位置）と、その版でのコンパイル。
3. World Scientific の AI 方針と IJFCS の投稿規程の確認（著者）。
4. 日本語版の追随。
5. 新しい Corollary 4.4 と書き直した導入・結論の再査読。
