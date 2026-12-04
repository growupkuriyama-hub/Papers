# 02 — 一次文献・新規性監査（2026-12-04）

凡例: 読んだ範囲 = 「本文」(全文または主要節をツール経由で取得)、「要約」(抄録・目次・二次記述のみ)、[ABSTRACT ONLY]、[UNAVAILABLE]。
注意: 本文取得はウェブ取得ツール経由の抽出であり、頁番号は抽出結果による。逐語引用はしない。

## A. 語順（Steedman 系・U20）

| 文献 | 読んだ範囲 | 本当に示したこと | 仮定 | 今回との差 | 新規性を覆す可能性 |
|---|---|---|---|---|---|
| Steedman, *A formal universal of natural language grammar*, Language 96(3):618–660, 2020, doi:10.1353/lan.2020.0043（著者ページ版 schroeder2.pdf） | 本文（約 10 万字分を抽出、残り 2.5 万字は未読） | 各要素が次の要素の主要部範疇を選択する n 要素構文について、語順は「普遍命令順序」の分離可能順列に限られるという提案。U20 で非分離 2 順序 (g)=2413, (j)=3142 が未確認と主張。Dryer の 2413 の 5 言語（Kilivila, Yapese, Katu, Drehu, Teop）は形容詞がコピュラ・関係節標識・付加 AP を伴うとして退ける。22 分離順序のうち未確認は (h)=4213 のみ（Cinque と Nchare の和で）。頻度差は soft constraint（性能・習得）に帰す。Shupamem は 19 順序、(28t) は未解決と明記。 | CCG の Combinatory Projection Principle（二項・隣接・非空）、NOD は語彙が決める、外置は別 NOD | 今回の定理（後退交差合成 <B× を除くと Av(213)＝Cinque の 14）は本文に**明示されていない**。ただし本文 (20) の導出注記で <B× を使う順序がちょうど e,f,h,i,m,q,u,v であり、n=4 の事例は表に**暗黙に含まれる**（ツール抽出に基づく確認） | n=4 の事実は Steedman の表から読み取れる → n=4 だけなら新規性は弱い。一般 n の定理・Medeiros との同値・動詞群への横断は本文になし |
| Stanojević & Steedman, *Formal Basis of a Language Universal*, Computational Linguistics 47(1):9–42, 2021, doi:10.1162/coli_a_00394 | 本文（節番号まで抽出） | 純一階 CCG で NOD の標準線形化から導出可能な順列 = 分離可能順列（Thm 1, 2）、個数は大シュレーダー数（Thm 3）。完全 CCG への一般化は §3.5 で非形式的。TAG は 2413 を導ける（§6）。Medeiros の仮説は 14 しか合わないと評価。 | 純一階 CCG、固定 NOD、規則は全部使用可 | **規則部分集合ごとのクラス**（Av(213,312), Av(213), Av(312), 中心二項係数, 奇数番フィボナッチ…）は扱っていない（抽出範囲で確認） | 後続論文（2021–2026）で規則部分集合を扱った可能性は残る → [UNVERIFIED] |
| Cinque, *Deriving Greenberg's Universal 20 and its exceptions*, LI 36(3):315–332, 2005 | 要約＋Steedman 経由の順序表 | 24 中 14 順序が確認されるとし、単一の Merge 順序と句移動の独立条件から導く | 普遍的 Merge 順序 Dem>Num>A>N、N を含む構成素の左方移動 | 14 順序 = Av(213)（命令ラベル）であることを計算で確認（E3, 09） | 移動体系の一般 n での像が Av(213) と一致するかは未検証 [UNVERIFIED] |
| Dryer, *On the order of demonstrative, numeral, adjective, and noun*, Language 94(4):798–833, 2018; CLDF 版 cldf-datasets/dryerorder @9f6b663 (CC-BY-4.0) | データ本体（Table1 等）を取得・集計。論文本文は [ABSTRACT ONLY] | 576 言語、18 順序が優勢順序として出現。2413 (Num-N-Dem-A) は 5 言語 / 3 属 / 2 語族 | 1 言語 1 優勢順序 | 今回の E3 の集計は再現（自前計算） | — |
| Cinque 2025, *The superiority of a movement approach to Greenberg's U20 (a reply to Dryer 2018)*, STAR 1.1.7 | [ABSTRACT ONLY] | Dryer の 4 つの反例順序に反論 | — | — | Dryer の反例の地位は係争中 |
| Medeiros, *Stack-Sorting Grammar* (Nordlyd), *ULTRA* (Front. Psychol. 9:155, 2018), lingbuzz 006229 (2021) | 要約 | 中立語順は普遍基底「主要部–補部–指定部」の stack-sortable（231 回避）順列に限るという提案。U20 に適用 | 単一スタックの一方向パーサ | Medeiros の U20 集合 = Av(213)（命令ラベル）= Cinque14 を計算で確認。**CCG−<B× との同値**は Medeiros に無い（要約範囲） | Medeiros が CCG との関係を論じている可能性 [UNVERIFIED] |
| Bose, Buss & Lubiw 1998; 分離可能順列 = Av(2413,3142) | 二次（arXiv 1007.1014 の命題 1.1 の記述） | 既知 | — | 今回は前提として使用 | [KNOWN] |
| Knuth（スタックソート可能 ⇔ 231 回避） | 二次（Wikipedia 等） | 既知 | — | 今回の系（Medeiros 同値）で使用 | [KNOWN] |
| Huang, Zhang, Gildea & Knight, *Binarization of SCFGs*, CL 35(4):559–595, 2009; Gildea, Satta & Zhang 2006; Zhang & Gildea 2007 | [ABSTRACT ONLY] | 二値化可能性と順列の関係（ITG・分離可能）、因子分解 | — | E1 の wfree は「一方の側を区間に保つ二値化の fan-out」と同型の可能性が高い | **wfree の結果は既知の可能性が高い** → 新規性を主張しない |
| Ferrer-i-Cancho ほか（swap distance minimization, arXiv 2404.14192; 2604.01938; 2604.26726） | 要約 | 置換多面体上の swap 距離最小化が語順頻度を形作るという提案（n=3,4） | — | 頻度の連続的説明。今回は硬い制約の階層 | 頻度側では競合仮説として扱う |
| Martin, Holtz, Abels, Adger & Culbertson 2020 ほか（人工言語学習） | 要約（二次言及） | 学習者は階層と同型な順序を好む | — | 頻度・学習バイアス側 | — |
| Barbiers, Bennis & Dros-Hendriks 2017 *Merging verb clusters* (Linguistic Variation); Dros-Hendriks 学位論文（Leiden） | 要約 | オランダ語方言 3 動詞群で 2-1-3 だけが出現しない（性質 (ii)）。1-3-2, 3-1-2 は非動詞的 3 を伴う昇順と主張 | SAND I/II | 3 動詞群の欠落 = Av(213) の n=3 と一致（今回の指摘） | 欠落の説明自体は彼らが別の形で与えている |
| Koller & Kuhlmann, EACL 2009 | 要約 | CCG と TAG は同じ導出木言語を生成するが線形化機構は比較不能 | 純 CCG | B との接続の背景 | [KNOWN] |

## B. 計算能力の上限

| 文献 | 読んだ範囲 | 示したこと | 今回との差 |
|---|---|---|---|
| Michaelis 1998/2001; Harkema 2001 (LACL 2001, LNCS 2099) | 要約 | Shortest Move Constraint 付き Minimalist Grammar = MCFG（弱同値） | 「独立に動機づけられた局所性原理 ⇒ 有界 fan-out」は**既に定理として存在** |
| Kanazawa, Michaelis, Salvati & Yoshinaka 2011 | 要約 | SPIC を加えた MG は well-nested に真に含まれる | 同上（局所性 ⇒ 部分クラス） |
| Salvati（SMC なし MG の所属問題と MELL） | 二次（arXiv 1012.2661 の言及） | SMC を外すと所属問題が未解決問題と同値 | — |
| Maletti & Schiffer, Strong equivalence of TAG and CCG (TACL 9, 2021; arXiv 2205.07743) | 要約 | 木言語レベルの強同値 | — |
| Kuhlmann, Koller & Satta, *Lexicalization and generative power in CCG* (CL 2015) | 要約（ResearchGate 抜粋） | 規則制限が生成力に影響 | 今回の「規則部分集合ごとの線形化クラス」は弱生成能力ではなく選択連鎖上の強い性質 |

## C. 語順・形態の情報交換

| 文献 | 読んだ範囲 | 示したこと | 今回との差 |
|---|---|---|---|
| Koplenig, Meyer, Wolfer & Müller-Spitzer, PLoS ONE 12(3):e0173614, 2017 | 要約 | 約 1200 言語の聖書翻訳で語順情報と語構造情報の統計的トレードオフ | 経験的トレードオフは既知。今回の E4 の玩具モデルは Fano 型境界の言い換えにとどまる |

## D. 下正則

| 文献 | 読んだ範囲 | 示したこと |
|---|---|---|
| Graf, *Subregular linguistics: bridging theoretical linguistics and formal grammar*, Theoretical Linguistics 48(3–4):145–184, 2022（返答 245–278） | 要約 | 音韻・形態・統語に subregular（特に TSL）の並行性があると論じる。移動も TSL と主張する後続研究あり |

## E. 反復学習

| 文献 | 読んだ範囲 | 示したこと |
|---|---|---|
| Griffiths & Kalish, Cognitive Science 31:441–480, 2007 | 要約 | 事後分布からサンプルする学習者の反復学習は事前分布に収束 |
| Kirby, Dowman & Griffiths, PNAS 104(12):5241–5245, 2007 | 要約 | MAP 学習者ではバイアスが増幅されうる |

## 新規性判定のまとめ

- 分離可能性 ⇔ 二項連続合成（CCG）: [KNOWN]（S&S 2021）。
- 幅 wfree（A2 の量）: 機械翻訳の二値化・LCFRS fan-out の文献と同型である可能性が高い → 新規性を主張しない。
- **規則部分集合 R ごとの CCG 連鎖線形化クラス、特に R = {>,<,<B,>B×} ⇒ Av(213)（一般 n）**: 抽出範囲の Steedman 2020 / S&S 2021 / Medeiros 要約には無い。n=4 の事例は Steedman (20) に暗黙。後続文献の網羅検索は未完 → 新規性は [UNVERIFIED]（「見つからなかった」であり「存在しない」ではない）。
