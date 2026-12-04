# 02 一次文献

ラベル：[READ] 本文の該当部分を読んだ／[ABSTRACT ONLY] 要旨・書誌・二次資料のみ／[UNAVAILABLE] 取得不能。今回のセッションで確認した範囲を書く。前回までに確認した書誌（Perfors ら 2011、McCoy ら 2020、Yedetore ら 2023、Kam ら 2008、Berwick ら 2011 など）は Round 3 の `02_LITERATURE.md` を参照。

| 著者・年 | リンク | 範囲 | 観測情報 | 事前構造 | 現象 | 学習目標 | 証明/実験 | 今回との関係 |
|---|---|---|---|---|---|---|---|---|
| Clark & Eyraud 2007, JMLR 8:1725–1745 | jmlr.org/papers/v8/clark07a | [ABSTRACT ONLY] | 正例の文字列 | 代入可能言語という言語クラス | 文脈自由言語（論文中で助動詞前置を議論することで知られる。本文は今回未確認） | 統語的合同の同定 | 多項式の特性集合による極限同定の証明 | 項目水準の存在的代入。今回の (N-M∃)：英語の一致は代入可能でなく、この仮説クラスでは単純主語でも一致が崩れる |
| Pearl & Sprouse 2013, Language Acquisition 20(1), doi:10.1080/10489223.2012.738742 | escholarship.org/uc/item/1tf6r4cf | [ABSTRACT ONLY]（講義資料を含む） | 子ども向け発話に構文注釈をつけたコーパス | 空所の経路（容器の列）を表す構造 | 島制約 | 島の効果の再現 | 確率的な学習器のシミュレーション | `05` §8：今回の閾値学習者が島を学べるかは λ_island 次第。経路の表現を学習者に与えている点が今回の O0 と異なる |
| SCiL 2024 の論文（著者名は今回確認していない） | aclanthology.org/2024.scil-1.5 | [ABSTRACT ONLY] | — | — | 島制約 | Pearl & Sprouse の学習器の限界 | 入力（intake）の仮定を変えたシミュレーション | 島の学習が入力の想定に敏感であること。λ_island の測定の必要性と整合 |
| Ambridge, Rowland & Pine 2008, Cognitive Science 32(1):222–255, doi:10.1080/03640210701703766 | MPI の書誌ページ | [ABSTRACT ONLY] | 誘発産出（子ども） | — | 複雑な極性疑問 | — | 実験 | 要旨によれば、子どもは構造依存性の誤りをときどき産出し、助動詞重複の誤りの型は入力の表層的な共起に敏感だった。今回の定理 A は誤りの型（重複）を予測しない。予測するのは H と C の選択だけ |
| Bock & Cutting 1992 ほか（clause-boundedness） | PMC4528622（Gillespie & Pearlmutter 2013） | [ABSTRACT ONLY]（Gillespie & Pearlmutter の要旨経由） | 成人の誘発産出 | — | 一致の attraction | — | 実験 | 節の境界の仮説：関係節内の名詞は前置詞句内の名詞より誤りを生みにくいとされた。Gillespie & Pearlmutter は時間的な要因をそろえた比較で、この効果が再現しない可能性を報告（要旨）。今回の予測 P4（`12`）は型ごとの非診断データの量に依存するので、この論争に別の説明変数を加える |
| Nozari ほか（Revisiting Agreement） | escholarship.org/uc/item/6dc6q5wq | [ABSTRACT ONLY] | 子どもの産出（参照コミュニケーション課題） | — | 一致の attraction | — | 実験 | 要旨によれば、英語の 5 歳児で頑健な attraction、6 歳以上で attraction asymmetry。子どもの一致は「頭の名詞のみ」ではない。今回の定理 U は能力（competence）の読み出しの選択であり、産出の誤りの率は予測しない |
| Franck ほか 2004, J. Neurolinguistics（フランス語児） | unige.ch のリポジトリ | [ABSTRACT ONLY] | 子どもの産出 | — | 一致 | — | 実験 | 発達とともに attraction の型が変わるという報告（要旨） |
| Vigliocco ほか / Negro & Chanquoy（Springer 1023/A:1008038127807） | link.springer.com | [ABSTRACT ONLY] | 子ども・成人の産出（書字） | — | 一致 | — | 実験 | 要旨によれば、年少児は体系的な数の誤り、5 年生以降で attraction の誤り。attraction は一致処理の自動化の副産物とされる |
| UD-English-CHILDES（Yang ら 2025, arXiv 2504.20304） | arxiv.org/abs/2504.20304 | 前回確認 | — | — | — | — | — | 今回の計数の資料。silver ファイルがコーパス単位で重複することは今回判明（`01`） |
| Crain & Nakayama 1987; Legate & Yang 2002; Pullum & Scholz 2002; Clark & Lappin 2011 | — | [UNAVAILABLE]（本文は今回も未取得） | — | — | — | — | — | 前回と同じ |

## 文献から確認できた事実のうち、今回の主張に効くもの

1. 一致の attraction は成人の産出で頑健に観察され、子どもでもおそらく 5 歳ころから見られる（要旨レベル）。今回の結論「一致は英語の CDS では強い POS の事例ではない」は**能力の水準の主張**で、産出の誤りがないことを意味しない。
2. 子どもの複雑な極性疑問は 6〜7 歳でも正答が約 65% にとどまり、助動詞重複が主な誤りだという報告がある（Ambridge ら、要旨と後続論文の要旨）。定理 A は H と C の選択しか扱わないので、重複の誤りは説明しない。
3. 島制約の学習モデルは、空所の経路を構造として学習者に与えている（Pearl & Sprouse、要旨レベル）。

## 結論を覆しうる先行研究（未確認）

- 一致と助動詞前置を同じ分布的な原理で扱った研究。今回の検索では見つけていないが、網羅的ではない。
- 子ども向け発話で、主語の複雑さが疑問文と平叙文で異なる率（ρ_noaux）を測った研究。今回の定理 R の実測は、これが既知なら新規性が下がる。
- Clark & Eyraud 2007 の本文で、一致による反例がすでに論じられている可能性（代入可能言語の限界として知られている可能性が高い）。その場合、(N-M∃) は [KNOWN]。
