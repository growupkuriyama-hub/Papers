# PROJECT2_HUMAN_GRAMMARS_ROUND1_FULL — The Mathematical Laws of Possible Human Grammars, Round 1 (統合版)

2026-12-04. 各節の出典ファイル名を見出しに示す。本文は各ファイルと同一（省略なし）。


---

<!-- SOURCE FILE: 00_PROGRESS.md -->

# 00_PROGRESS — Project #2 RESET, Round 1: The Mathematical Laws of Possible Human Grammars

開始: 2026-12-04 (JST) / Claude Opus 5.5 セッション

## 目的
自然言語に可能な文法と不可能・稀な文法を分ける原理について、本質的に新しい数学的説明を与えられるかを探索する。候補 A〜E（＋任意の F）を競争させ、GO / CONDITIONAL GO / NO-GO を判定する。成功を演出しない。

## 基点
- repository: growupkuriyama-hub/Papers
- main HEAD (2026-12-04 `git ls-remote` で確認): `04b687c40cabd6afaed7520426af65a8aa0ff37d`（報告値と一致）
- 研究ブランチ `project2/possible-human-grammars-research`: リモートに**存在しなかった**ので main から新規作成（ローカル）
- 凍結 POS ブランチ `project2/poverty-of-stimulus-research`: `37a91226492c24a9cea0584a300b43d92b73c6f6`（報告値と一致、読み取り専用参照のみ・履歴は混ぜない）
- `project2/hierarchical-observation-research`: `3c2dc272c0a18d31b7d12ebde912096c00224cc6`（読み取り専用）

## 権限
- 読み取り: 可（公開リポジトリの clone）
- **push: 不可**。このセッションでリポジトリへの書き込み権限の付与が拒否された（auto-mode classifier による拒否）。迂回しない。
- → ローカル commit に切り替え。最後に git bundle（基点 main 04b687c4 を明示、`git bundle verify` 済み）、ZIP、統合 Markdown を生成し、チャットに添付して回収可能にする。

## 予定
1. 01 研究資産棚卸し
2. 02 一次文献・新規性監査（Steedman 2020, U20/Cinque, 分離可能順列, MCFG/LCFRS, 格と語順, subregular, iterated learning）
3. 08 実験プロトコルを先に保存 → code/ で n≤7 全順列の幅計算等
4. 03–07 各候補の探索
5. 10 採点 → 11 旗艦定理 → 12 敵対的監査 → 13 判定 → 14 次ラウンド依頼書
6. 統合版・bundle・ZIP

## 状態（2026-12-04 終了時）
- [x] 00 開始記録
- [x] 01 資産棚卸し / 02 文献・新規性監査
- [x] 03–07 候補 A–E（D は文献要約＋自明な観察のみの部分評価）
- [x] 08 実験プロトコル（事前登録）→ 09 結果（E1–E6; E2b/E5/E6 は事後追加の探索的実験と明記）
- [x] 10 採点 / 11 旗艦定理設計 / 12 敵対的監査 / 13 判定 / 14 次ラウンド依頼書
- [x] 統合版 PROJECT2_HUMAN_GRAMMARS_ROUND1_FULL.md
- [x] git bundle / ZIP（チャットに添付）

## 結論の要約
- 当初目標（チョムスキー階層級の新法則）: NO-GO（今回の証拠では）。
- A を狭めた形「規則一つの差」: CONDITIONAL GO（新規性確認・Proposition N1・独立領域の事前登録検定の三条件）。
- 主定理（証明済み）: 純一階 CCG の連鎖線形化で、後退交差合成 <B× を除くと Av(213)（Catalan; n=4 で Cinque 14、= 単一スタック整列）、全規則で Sep（既知）、交差合成なしで Av(213,312)。

## 未完の仕事
- 新規性の網羅確認（Steedman 2020 残り、後続論文、Medeiros 全文、Abels 2016）。
- Proposition N1（項を伴う背骨構造）。
- 独立領域の事前登録検定。
- 03 Cor. A.2 の一般 n の細部。

## 次に実行すべき操作
1. 著者が push する場合: bundle を取り込み `git push origin project2/possible-human-grammars-research`（14_NEXT_PROMPT.md §1）。
2. Round 2 を始める場合: 14_NEXT_PROMPT.md を使う（使うかどうかは著者の判断）。
bundle からの再開: `git clone project2_round1.bundle -b project2/possible-human-grammars-research Papers-r1`（bundle は main 04b687c4 を前提とする差分のみなので、先に main を持つ clone に `git fetch <bundle> project2/possible-human-grammars-research` するのが確実）。


---

<!-- SOURCE FILE: 01_RESEARCH_ASSET_AUDIT.md -->

# 01 — 研究資産の棚卸し（短時間・main @ 04b687c4 を読み取りで確認）

確認方法: 各ディレクトリの `PAPER.yaml` と `main.tex` の定理環境一覧のみ。本文の証明は今回読み直していない（[UNVERIFIED] の範囲）。

| 資産 | 現状（PAPER.yaml 記載） | 中心結果 | 今回の探索で使えるか |
|---|---|---|---|
| `01_fixed-h-cfg` (TCS #1, TCS-D-26-00494R1) | R1 再投稿済み・査読中 | fixed-s learning theorem（`thm:main`）、soundness/completeness、多項式時間再構成、線形標的の多項式特徴データ、refinement が指数的特徴データを強いる命題 | **使えない（直接は）**。対象は CFL の分布学習で、語順の置換クラスとは対象が違う。「特徴データ量」の考え方は候補 A3（学習との接続）の比較対象として参照のみ。 |
| `02-v3-cfg-typing-classification` | skeleton | 擬多様体境界 LG、U₁ 型付け分類 | 使えない。有限半群の分類は今回の順列クラスと無関係。 |
| `02-v4-fixed-s-mcfg`（研究集成） | 研究集成・fan-out 2 境界は OPEN で凍結 | MCFG の固定型付け下の結果群 | 候補 B の「fan-out」の語彙として参照のみ。今回の B は「なぜ MCS か」であり、fan-out 2/rank 2 の特徴データ問題に戻ることは依頼書 B2 で禁止。 |
| `02-v5-mcfg-regular-skeletons` | 第2稿 | 正則骨格の L ECom 境界 | 使えない。 |
| `09_typed-fcp-fkp` | IJFCS 向け記述計算量 | 文脈 vs 核の簡潔性ギャップ | 使えない（今回の主題に寄与する補題なし）。 |
| `project2/poverty-of-stimulus-research` @37a91226 | 凍結 | — | 方法論上の教訓のみ（12 に反映）。履歴は今回のブランチに混ぜていない。 |

## 結論
著者の既存定理は、今回最終的に浮上した対象（選択連鎖の線形化＝順列クラスと CCG 規則集合の対応）に**直接は適用できない**。無理に適用しない。著者の専門性が効くのは次ラウンド以降の (i) 木（依存構造）への一般化における言語族の表現論、(ii) 「規則を一つ除くと何が学習・生成できなくなるか」の形式言語論的な議論、の二点と見込む（[CONJECTURE]）。


---

<!-- SOURCE FILE: 02_LITERATURE_AND_NOVELTY.md -->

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


---

<!-- SOURCE FILE: 03_A_WORD_ORDER.md -->

# 03 — Candidate A: 語順普遍性の数学的説明

## 0. 研究質問（一文）
選択連鎖（各要素が次の要素の主要部範疇を選択する構文。例: Dem>Num>A>N、動詞群 V1>V2>V3）の語順として可能なものと不可能・稀なものを分ける原理は何か、そしてそれは独立に動機づけられた文法・処理の原理から導けるか。

既知の現象（正例・境界例・反例を分ける）:
- 正例: U20 の Cinque 14 順序（全て Dryer 2018 で優勢順序として出現）。オランダ語方言 3 動詞群の 123, 132, 231, 312, 321。
- 境界例: Dryer で少数出現する 1324 (Dem-A-Num-N, 3言語), 2134 (Num-Dem-A-N, 2), 4213 (N-Num-Dem-A, 1)。Shupamem（Nchare 2012）の言語内 19 順序。Abels 2016 の 4 動詞群で弱く確認される f=2143, h=4213, m=1324。
- 反例候補: Dryer の 2413 (Num-N-Dem-A) 5言語（Steedman は分析上の理由で退ける）。

## 1. 記法
命令ラベル 1..n（1 が最上位。U20 では 1=Dem, 2=Num, 3=A, 4=N）。語順 π は左から読んだラベル列。pos_π(x) は位置。パターン包含は通常の意味。Av(B) は B の全パターンを避ける順列の集合。

**純一階 CCG の連鎖モデル**（S&S 2021 §3.4 の設定）: 語 k<n は範疇 X_k |_k X_{k+1}（d_k∈{/,\}）、語 n は X_n。導出 = [1,n] の二分括弧付け T。節点 ν=([i..k],[k+1..j]) で左（命令上位）が関数子、d_k='/' なら関数子が前。j=n なら適用（> / <）、j<n なら合成で、d_k=d_j なら調和（>B / <B）、異なれば交差（>B× if d_k='/', <B× if d_k='\'）。構成素 [i..j] (j<n) の範疇は X_i |_{d_j} X_{j+1}。
L_n(R) := {π(T,d) : すべての節点の規則が R に入る}。

## 2. 結果

### Lemma A.1 (gap-sign invariance) [PROVED IN THIS RUN]
*Statement.* For every slash vector d and every derivation T, in π(T,d) we have pos(k) < pos(k+1) iff d_k = '/', for every 1 ≤ k < n.
*Proof.* Exactly one internal node of T splits the gap between k and k+1 (the least common ancestor of the leaves k and k+1); k lies in its left part and k+1 in its right part. Each part occupies a contiguous block of positions (induction on T), and the left part precedes the right part iff d_k='/'. ∎

*Corollary A.2* [PROVED; 計算で n≤7 確認] L_n(all rules) restricted to slash vector d equals Sep_n ∩ {π : IDes(π)=d}, where IDes(π)_k = [pos(k)<pos(k+1)]. Hence Sep_n is partitioned into 2^{n−1} "fibres". （包含 ⊆ は補題、⊇ は S&S Thm 2 で π を導く語彙の d が補題により IDes(π) に限られることから。）単一語彙で順序が一つに決まるのは d が定数のとき、すなわち 1234…n と n…21 だけ（n=4 で計算確認、一般の n では「d が符号を変える箇所で二通りの括弧付けが k と k+2 の相対順序を変える」ことから。ここは証明の概略のみ [CONDITIONAL: 細部未記述]）。

言語学的意味: 命令上で**隣接する**要素対（Dem–Num, Num–A, A–N）の相対順序は語彙で固定され、**非隣接**対の相対順序だけが導出（合成による括弧付けの変更）で変わり得る。

### Theorem A.3 (rule subsets ↦ classical classes) [PROVED IN THIS RUN except where marked]
For every n ≥ 1:
1. L_n({>,<}) = L_n({>,<,>B,<B}) = Av_n(213, 312), of size 2^{n−1} (the "mirror" orders of the fixed hierarchy).
2. **L_n({>,<,<B,>B×}) = L_n({>,<,>B,<B,>B×}) = Av_n(213)**, of size C_n (Catalan).
3. L_n({>,<,>B,<B×}) = L_n({>,<,>B,<B,<B×}) = Av_n(312) (mirror image of 2).
4. L_n(all six rules) = Av_n(2413,3142) = Sep_n [KNOWN: S&S 2021 Thms 1–2].
5. [EXPERIMENT ONLY, n ≤ 7] |L_n({>,<,>B×})| = |L_n({>,<,>B,>B×})| = 1,2,5,13,34,89,233 (odd-indexed Fibonacci); |L_n({>,<,<B×,>B×})| = 1,2,6,20,70,252,924 (central binomial); |L_n(all but one harmonic rule)| = 1,2,6,21,80,322,1347 (sequence not identified in this run).

*Proof of 2, inclusion "⊆" (no <B× ⇒ 213-avoiding).*
Suppose π = π(T,d) uses no <B× and contains 213: labels a<b<c with pos(b)<pos(a)<pos(c). Let ν be the least common ancestor of {a,b,c} in T, splitting gap k, with children L=[i..k], R=[k+1..j]. Since L, R are label intervals and a<b<c, either (i) a∈L and b,c∈R, or (ii) a,b∈L and c∈R.
(i) L and R occupy two contiguous position blocks, so a is before both b, c or after both — contradicting pos(b)<pos(a)<pos(c).
(ii) c∈R comes after a,b∈L, so L precedes R: d_k='/'. Let μ be the least common ancestor of {a,b} (a node inside L) splitting gap k' with a ≤ k' < b; since b precedes a, d_{k'} = '\'. Walk up from μ to L: P_0=μ ⊂ P_1 ⊂ … ⊂ P_r = L. Right endpoints r(P_s) are non-decreasing and end at k. Whenever r(P_{s+1}) > r(P_s), P_s is the left child of P_{s+1}, so P_{s+1} splits gap r(P_s). Let e_0<e_1<…<e_m be the distinct right endpoints (e_0=r(μ), e_m=k). Then for each t<m there is a node Y_t on the path splitting gap e_t with right endpoint e_{t+1}. All these nodes and μ have right endpoint ≤ k < c ≤ n, so they are composition nodes. μ uses <B× iff (d_{k'}, d_{e_0}) = ('\','/'); Y_t uses <B× iff (d_{e_t}, d_{e_{t+1}}) = ('\','/'). The sequence d_{k'}='\', d_{e_0}, …, d_{e_m}=d_k='/' starts with '\' and ends with '/', so some consecutive pair is ('\','/'), i.e., some node uses <B×. Contradiction. (>B is never used in the argument, so the inclusion holds with or without >B.) ∎

*Proof of 2, inclusion "⊇" (every 213-avoider is derivable with {>,<,<B,>B×}).* Induction on n; n ≤ 1 trivial. Let π ∈ Av_n(213) and write π = σ 1 τ. If x∈σ, y∈τ, x<y, then (x,1,y) is a 213 occurrence; hence every label of σ exceeds every label of τ, i.e., labels(τ) = {2..m}, labels(σ) = {m+1..n}, and σ, τ avoid 213. By induction take derivations (T_τ, d_τ) of τ on the chain [2..m] and (T_σ, d_σ) of σ on [m+1..n] using only {>,<,<B,>B×}.
- σ, τ both nonempty: T = [[1 T_τ] T_σ], d_1='/', d_m='\', other slashes from d_τ, d_σ. Root: application ('<' since d_m='\'), giving σ before [1..m]. Node ([1],[2..m]): composition with (d_1,d_m)=('/','\') = >B× ∈ R, giving 1 τ. Nodes of T_τ with right endpoint m were applications in the stand-alone derivation; now they are compositions with d_m='\', hence <B (if their split slash is '\') or >B× (if '/') — both in R. Other nodes of T_τ and all nodes of T_σ keep their rules.
- τ empty: π = σ 1, root ([1],[2..n]) with d_1='\', rule '<'.
- σ empty: π = 1 τ, root with d_1='/', rule '>'.
∎

*Proof of 3.* Reversing π and flipping every slash maps derivations to derivations, swapping > ↔ <, >B ↔ <B, >B× ↔ <B×, and maps 213 ↔ 312. ∎
*Proof of 1.* "⊆": no crossed rule, so by 2 and 3 π avoids 213 and 312. "⊇": in Av(213,312) the label 1 is at an end (else b 1 c is 213 or 312); recursing gives the right-branching tree with applications only. Size 2^{n−1}. ∎

**計算検証**: (2),(3) は n ≤ 8 で全列挙一致（E2c）、全規則集合の像は n ≤ 7 で E2b。

### Corollary A.4 (three accounts coincide on chains) [PROVED for (a)⇔(b)⇔(d); (c) at n=4 only]
On a selection chain the following sets coincide:
(a) L_n({>,<,<B,>B×}) — CCG without backward crossed composition;
(b) orders that Knuth's single stack sorts into the bottom-up interpretation order n, n−1, …, 1 (Medeiros-style stack-sorting) — because sortable-to-increasing ⇔ Av(231) [KNOWN, Knuth], and complementation x ↦ n+1−x maps 231 to 213;
(c) at n=4: Cinque's (2005) 14 attested U20 orders (= Medeiros's set; verified by computation, E3);
(d) Av_n(213).
At n=3 the set is all orders except 213, which is exactly the one three-verb-cluster order reported absent in Dutch dialects (Barbiers, Bennis & Dros-Hendriks 2017; Dros-Hendriks thesis) with 1 = highest verb.

言語学的意味（専門外向け）: Steedman の CCG 理論と、Cinque/Abels–Neeleman の「N を含む構成素の左方移動」理論と、Medeiros の「単一スタックの処理器」理論は、選択連鎖の上では **CCG の規則一つ（後退交差合成）の有無**という一つのスイッチの両側として同じ数学的対象に並ぶ。U20 の非対称性（前置修飾語は固定順、後置は可変）は Sep からは出ない（Sep は左右反転で閉じる）が、Av(213) は左右非対称であり、その非対称性は「後退交差合成の欠如」と同値。

### Proposition A.5 (fixed-hierarchy block degree) [PROVED IN THIS RUN; elementary, likely folklore]
Let wfix(π) = max_k blocks_π({k,…,n}) (block degree of the chain dependency tree). Then wfix(π) ≤ k iff π avoids every pattern of length 2k+1 whose odd positions carry the k+1 largest values and whose even positions carry the k smallest values; there are (k+1)!·k! such patterns. For k=1: Av(213,312); for k=2: 12 patterns of length 5 (計算で n≤9 の基底と一致).
*Proof.* If some suffix {m..n} has ≥ k+1 blocks, pick one element in each of k+1 blocks and one element (label < m) in each of the k gaps between consecutive chosen blocks: this is such a pattern. Conversely an occurrence with large values ≥ x and small values < x gives ≥ k+1 blocks for the suffix {min large..n}. ∎
帰結: TAG 的な「固定階層で block-degree ≤ 2」は n=4 で **24 順序すべて**を許す（E1）。TAG の強生成能力は U20 に何の制約も課さない（S&S §6 の 2413 の指摘と整合）。

### A2 の幅 wfree [EXPERIMENT ONLY / 新規性主張しない]
- wfree=1 ⇔ 分離可能（n≤8 で確認、[KNOWN]）。
- |wfree ≤ 2| = 1,2,6,24,120,718,4950,37888,311704 (n=1..9)。n ≤ 5 では全順列。最初の制限は n=6（基底 362514, 415263）。長さ 9 までの基底は 2+16+20+4 = 42 個、有限か不明。単純順列を n=4..9 で 2,6,44,280,1862,12570 個含む。
- 逆元で閉じない（n=6 で 2 個、n=7 で 88 個の差）。反転・補で閉じる。→「意味側で連続・文字列側で ≤2 塊」（LCFRS fan-out）と「文字列側で連続・意味側で ≤2 断片」（逐次処理の断片数）は n≥6 で異なるクラス。
- 言語学的評価: 4 要素データでは何も判別しない。6 要素以上の自由な連鎖語順のデータは事実上ない。**A2 の幅は言語学的に検証不能に近い** → [FAILED ROUTE as the main line]。

## 3. 経験的検証（E3, Dryer 2018, 576 言語）

| クラス | |C| | C 内の出現順序 | 違反（言語/属/語族） | C 外の出現順序 | C 内の未出現 |
|---|---:|---:|---|---|---|
| Mirror = Av(213,312) | 8 | 8 | 96/53/30 | 10 順序 | なし |
| **Av(213)**（Cinque=Medeiros=CCG−<B×） | 14 | 14 | 11/8/6 | 1324, 2134, 2413, 4213 | なし |
| Sep（Steedman） | 22 | 17 | 5/3/2 | 2413 | 2143, 2314, 3124, 3214, 3241 |
| wfix≤2（TAG 連鎖） | 24 | 18 | 0 | — | 6 |

- Sep が Av(213) に加えて許す 8 順序のうち、Dryer の優勢順序に出るのは 3 つ（1324, 2134, 4213、計 6 言語）。残り 5 つは Shupamem の言語内変異としてのみ支持。
- 2413 の 5 言語のうち、Yapese と Kilivila について Dryer 自身が「形容詞は動詞ではない」とコード化（Table 3/4/7）。Steedman の反論（形容詞は関係節・コピュラ構造）は「非動詞的だが関係節標識付き」という可能性を残すので**決着していない**。
- [EXPERIMENT ONLY, post hoc] 22 分離順序上で log(1+属数) と各量の Spearman: wfix で 0.62、ファイバーサイズで 0.41、反転数最小で 0.34（小さいほど頻度高）。固定階層への同型性（mirror）が頻度を最もよく予測するのは既知の知見（Culbertson ら）と整合。

## 4. 純 CCG の言語内予測の反例 [COUNTEREXAMPLE]
「言語内の語順集合 = ∪_{d∈箱} G(d,R)（R は言語全体で固定）」という純モデルの強い予測は、Shupamem の 19 順序で**偽**: 64×27 通りの (R, 箱) のどれも 19 を正確に生成しない。最も近いのは全規則・全箱で、ちょうど Shupamem に無い分離順序 1423, 4123, 4213 を過剰生成する（E2）。Steedman 自身の分析は素性 ±F 等を使い、(28t) を未解決としている。→ 言語内変異の予測には語彙素性が必須で、純モデルの「箱閉包則」は採用しない。

## 5. 失敗したルート
- [FAILED ROUTE] 逐次処理の「未統合断片数」（接頭辞の命令区間数の最大）: n=4 では 2413/3142 と分離順序（例 1324）を区別しない。
- [FAILED ROUTE] ペア順序からの学習: π はペアの相対順序で決まり、刺激の貧困は生じない。学習可能性は 2413 を排除しない。
- [FAILED ROUTE] 「単一語彙で唯一の順序になる」(rigid) を頻度・可能性の基準にする案: 一意になる 14 順序は 1423, 3412, 4132（Cinque 内で計 30 言語）を外し、未出現の 3214 を含む。
- [FAILED ROUTE] C との接続（非分離順序は追加の識別情報を要するか）: 範疇が区別される U20 では役割回復は自明。同範疇連鎖では必要情報は log|S| の数え上げに帰着。

## 6. A の到達点と残る急所
- T1（表現）: 規則部分集合 ↔ 古典的順列クラスの対応（Theorem A.3）。証明済み。数学的には初等的。
- T2（説明）: 「なぜ <B× が無標/欠如か」はまだ説明していない。ただし Cor. A.4 により、文法側の制約が Medeiros の処理側の制約（単一スタック・下から上への解釈）と**外延的に同値**であることを示した。説明の候補は時間の非対称性（左から右への逐次解釈）で、これは左右対称な CCG 規則系には無い唯一の非対称性の源。
- T3（予測）: 二層仮説「核 = Av(213)、周縁 = Sep∖Av(213)（<B× を要する有標）、排除 = 非分離」。予測: 任意の選択連鎖領域で Av(213) の例外は分離可能である。現状データ: 名詞句の例外順序 4 中 3 が分離可能（2413 は係争中）、4 動詞群の弱い例外 f, h, m は全て分離可能、3 動詞群は例外なし。


---

<!-- SOURCE FILE: 04_B_COMPUTATIONAL_LIMITS.md -->

# 04 — Candidate B: 人間言語の計算能力の上限

## 研究質問
独立に支持される原理から、人間の統語の計算能力が（弱・強の意味で）制限される理由を導けるか。

## 現象（正例・境界例・反例）
- 正例: スイスドイツ語・オランダ語の交差依存（非文脈自由性の古典的根拠）。
- 境界例: ドイツ語のスクランブリング（高次では受容性が落ちる；Steedman 2020 が Joshi et al. 2000 を引いて言及）。
- 反例候補: 弱文脈依存性を超えるとされる現象（中国語数詞、古ジョージア語の Suffixaufnahme 等）— 今回は文献未確認 [UNVERIFIED]。

## 文献監査の結論（02 参照）
「局所性原理 ⇒ 有界 fan-out」は **既に定理がある**: Shortest Move Constraint 付き MG = MCFG（Michaelis; Harkema）、SPIC を足すと well-nested に真に含まれる（Kanazawa–Michaelis–Salvati–Yoshinaka 2011）。したがって B を「独立原理から MCS を導く」と立てると、既知定理の再発見になる危険が高い。

## 今回の数学的探索
1. **A との接続（連鎖上の強い能力）** [PROVED, Prop. A.5]: 固定階層で block-degree ≤ 2（TAG 的）を許すと n=4 の 24 順序すべてが許される。CCG（Sep）は 22、規則を一つ除くと 14。→ 弱生成能力では同値な TAG と CCG が、選択連鎖上の線形化では大きく違う（Koller–Kuhlmann 2009 の「線形化機構は比較不能」と整合、[KNOWN] の具体例）。
2. **核（<B× なし）の弱生成能力** [CONJECTURE]: 「CCG から <B× を除いても交差依存（非文脈自由言語）は生成できる」。根拠: 左右反転は > ↔ <、>B× ↔ <B× を入れ替え、非文脈自由性を保つ。したがって「片方の交差合成だけで非 CF 言語を生成できる」ことと「もう片方だけで生成できる」ことは同値。Steedman のオランダ語分析は >B× を用いる（文献上の記述、今回本文未確認）。証明には具体的な文法の構成が必要で未実施。
   → もし真なら、**U20 の核制約（Av(213)）と非文脈自由性は直交**する。人間言語が「交差依存を許すが 213 型の語順を避ける」ことが同じ形式系の中で両立する。
3. 禁止された循環の検査: 「有界 fan-out を仮定して有界 fan-out を得る」型の議論はしていない。

## 予測
- 交差依存を示す言語（オランダ語）でも、選択連鎖の中立語順で 213 は避けられる: 3 動詞群のオランダ語方言データ（2-1-3 不在）と整合。

## 監査
- 既知結果との重複: 大（SMC 定理）。
- 独立候補としての最大到達点: 「<B× なし CCG の弱生成能力の決定」程度の形式言語論文。言語学への衝撃は A に従属。
- 判定: **B 単独は NO-GO**。A の木への一般化（11 参照）の一部として吸収する。


---

<!-- SOURCE FILE: 05_C_INFORMATION_TRADEOFF.md -->

# 05 — Candidate C: 語順・形態・文脈の情報交換法則

## 研究質問
意味役割を誤り ε 以下で回復するための形態標示量と語順自由度の間に、再帰的文法に固有の達成可能領域があるか。

## 現象
- 語順自由・格豊富（ラテン語等）、語順固定・格乏しい（英語・中国語）、有生性で役割を識別する例。
- 既知の大規模証拠: Koplenig et al. 2017（約 1200 言語の聖書翻訳で語順情報と語構造情報の負の相関）。

## 今回の探索（E4）
最小モデル: 2 項（動作主・被動者）、順序 AVP/PVA を確率 1−f, f、各 NP が独立に確率 m で曖昧でない格標識を持つ。誤り e(f,m) = (1−m)^2 · min(f, 1−f)。

*Proposition C.1* [PROVED IN THIS RUN; trivial] 誤り ≤ ε を満たす最小標示率は m* = max(0, 1 − sqrt(ε / min(f,1−f)))。標示が運ぶ役割情報 (1−(1−m)^2)·h(f) は Fano 型下界 h(f) − h(ε) を満たす（数値表は 09）。

## 評価
- 結果は閉形式と Fano 不等式の言い換えに過ぎない（依頼書が禁じる型）。
- 再帰構造へ拡張しても、各階層で独立なら連鎖律で和になるだけと予想される [CONJECTURE]。非自明性が出るのは、異なる階層の順序選択が相関する（例: 調和性）場合だが、それは経験的パラメータの導入であり法則ではない。
- A との接続 [FAILED ROUTE]: U20 では範疇が区別されるため、非分離順序が追加の識別情報を要するという命題は立たない。同範疇の連鎖では必要情報は log|許容順序集合| に帰着（Sep: log 22, Av(213): log 14 at n=4）— 数え上げにすぎない。

## 判定
**NO-GO**（今回の範囲で、既知のトレードオフ研究と情報理論の言い換えを超える入口が見つからない）。


---

<!-- SOURCE FILE: 06_D_SUBREGULAR_UNIFICATION.md -->

# 06 — Candidate D: 統語論と音韻論の共通代数原理

## 研究質問
音韻と統語に制限された代数的計算機構が繰り返し現れる理由を、同一原理の必要十分性として示せるか。

## 文献監査（要約レベル）
Graf 2022（Theoretical Linguistics 48:145–184）が「音韻・形態・統語の subregular（特に TSL）並行性」を標的論文として論じ、5 本の論評と返答がある。移動を TSL とする後続研究もある（NSF PAR 記載の要約）。本文は未読 → 何がまだ統一されていないかを確定できていない。

## 今回の数学的探索（小）
*Observation D.1* [PROVED; trivial] Theorem A.3 の各クラスは、CCG 導出木の言語に**単一節点ラベルの禁止**（strictly 1-local な木制約: 「<B× 節点を含まない」等）を課した像である。文字列（語順）側ではパターン回避（非局所的・相対順位依存）制約に見える Av(213) が、導出木側では最も単純な局所制約になる。
- これは Graf の「表示を変えると局所的になる」という論点の一例だが、依頼書の警告（表示を変えれば任意の規則が局所的になる危険）にそのまま該当する。補助ラベル（スラッシュ方向）を与える費用が隠れている。

## 評価
- 音韻現象との「同一原理」はまだ何も示していない。音韻側の対応物（例: 調和の方向性の非対称性）が Av(213) の左右非対称性と同じ源（時間的非対称性）を持つかは興味深い問いだが、今回は未着手。
- 判定: **未評価に近い（文献要約＋自明な観察のみ）**。継続候補としては低。


---

<!-- SOURCE FILE: 07_E_CULTURAL_TRANSMISSION.md -->

# 07 — Candidate E: 言語の進化と学習可能性の統一

## 研究質問
伝達・学習・伝達目的を同時に定義したとき、ある文法構造のクラスが安定または到達しやすいことを数学的に特徴付けられるか。

## 文献監査（要約レベル）
- Griffiths & Kalish 2007（Cognitive Science 31）: 事後サンプリング学習者の反復学習は事前分布に収束。
- Kirby, Dowman & Griffiths 2007（PNAS 104）: MAP 学習者ではバイアスが増幅されうる。

## 今回の解析（A の文脈に限定）
仮説空間 = 連鎖上の CCG 文法 (d, R)。
*Proposition E.1* [KNOWN の適用] 学習者が事後サンプリングなら、定常分布は事前分布 P(d,R) そのもの（Griffiths–Kalish）。したがって「Av(213) 言語が多く Sep∖Av(213) 言語が少ない」ことは事前分布に <B× の低い事前確率を置けば再現されるが、それは結論の仮定である。
*Observation E.2* [PROVED; 対称性] 事前分布が規則の個数だけに依存する（例 P(R) ∝ exp(−λ|R|)）なら、P は左右反転について対称なので、Av(213) と Av(312) は同じ頻度になる。U20 の非対称性（Av(213) 側）は、左右非対称な要素（逐次処理の時間方向、産出・理解ノイズの非対称性）を伝達過程に入れない限り出ない。

## 評価
- E 単独では、Av(213) の非対称性について非循環な説明を与えない。A の T2 の構成要素（「時間非対称な伝達ノイズ」）として使える可能性はある [CONJECTURE]。
- 判定: **NO-GO（単独）**。


---

<!-- SOURCE FILE: 08_EXPERIMENT_PROTOCOL.md -->

# 08 — Experiment protocol (written BEFORE running; 2026-12-04)

All experiments are deterministic (no random seeds needed except where noted). Python 3 standard library only.
Code lives in `code/`. Outputs are written to `code/out/`. Commands are listed per experiment.

## Conventions

- Command order (Universal Order of Command / natural order of dominance): elements labelled 1..n, 1 = highest
  (for U20: 1 = Dem, 2 = Num, 3 = A, 4 = N). A word order is the sequence of labels read left to right, written
  as a permutation in one-line notation, e.g. Num-N-Dem-A = 2413.
- pos_π(x) = position of label x in π.
- blocks_π(S) = number of maximal runs of consecutive positions occupied by S.

## E1 — width hierarchy on chain linearizations (Candidate A2)

Definitions (fixed before computing):
- wfix(π) = max_{1≤k≤n} blocks_π({k,…,n})  — block-degree of the chain dependency tree 1→2→…→n
  (fixed right-branching hierarchy; = Kuhlmann's block-degree for this tree).
- wfree(π) = min over binary bracketings T of the interval [1,n] (every node of T is an interval [i,j] of
  command order) of max_{[i,j]∈T} blocks_π({i,…,j}).  Computed by O(n^3) interval DP.
- Sep = {π : wfree(π) = 1}. Check against 2413/3142-avoidance (known; Bose–Buss–Lubiw 1998) as a sanity test.

Computation: all π ∈ S_n for n ≤ 9.
Outputs: |{wfree ≤ k}|, |{wfix ≤ k}| for each n, k; minimal excluded patterns (basis elements of length ≤ 9) of
{wfree ≤ 2} and {wfix ≤ 2}; whether these sets are closed under pattern containment (checked, not assumed);
number of simple permutations in {wfree ≤ 2}.
Command: `python3 code/e1_width.py 9`

Pre-stated expectations (to be confirmed or refuted): Sep counts = large Schröder numbers 1,2,6,22,90,394,1806,8558,41586.
No expectation is stated for the width-2 counts; a finite basis is NOT assumed.

## E2 — gap-sign invariance and CCG lexicon fibres (Candidate A, within-language alternations)

Model ("pure first-order CCG over a chain", following Stanojević & Steedman 2021 §3.4): word k (k<n) has
category X_k |_k X_{k+1} with slash direction d_k ∈ {/, \}; word n is X_n. A derivation is a binary bracketing
of [1,n]; node ([i..k],[k+1..j]) is application if j = n, otherwise composition; the left (command-higher)
part is the functor; it precedes iff d_k = '/'. Composition is harmonic iff d_k = d_j, crossed otherwise.
Rule set R ⊆ {>, <, >B, <B, >B×, <B×}.

Claim to be proved in 03 (not assumed by code): the linear order of k vs k+1 equals d_k in every derivation.
Code: enumerate G(d,R) for all d ∈ {/,\}^{n-1}, all 2^6 rule sets R, n ≤ 7; verify the claim; tabulate fibre
sizes |Sep ∩ IDes^{-1}(d)|.
Test T-Shupamem (falsification test of the *pure* model, fixed before looking at which sets are generable):
does there exist a box D = D_1×…×D_{3} ⊆ {/,\}^3 and a rule set R with ∪_{d∈D} G(d,R) = the 19 Shupamem orders
(Nchare 2012 as reported by Steedman 2020: all except c=1423, d=4123, g=2413, h=4213, j=3142)?
Outcome YES or NO is reported either way. Same test for Cinque's 14 (as a single-language set it is meaningless,
so only reported for completeness) — NOT used as evidence.
Command: `python3 code/e2_ccg_fibres.py`

## E3 — Dryer (2018) data vs. candidate classes (Candidate A, empirical)

Data: cldf-datasets/dryerorder @ 9f6b663745555e343239935543387c9f81328890 (CC-BY-4.0), Table1 (576 languages,
one value each). Not redistributed; only aggregate counts and the commit hash are stored.
Classes compared (all defined before looking at the counts per class):
 Mirror (fixed tree, fan-out 1; 8 orders), Sep (22), Cinque-14 (as listed by Steedman 2020: a,b,c,d,k,l,n,o,p,r,s,t,w,x),
 Medeiros (231-avoiding relative to base N-A-Num-Dem), wfix ≤ 2 (TAG-like block-degree ≤ 2 on the chain), all 24.
Statistics per class: #orders, #attested orders inside, #languages/genera/families outside (violations),
#class orders unattested.
Additional check: for the 5 Num-N-Dem-A (2413) languages, report Dryer's own coding of whether the adjective
is a verb (Tables 3/4/7) — bears directly on Steedman's rebuttal.
EXPLORATORY (post hoc, labelled as such): Spearman correlation between log frequency and (i) fibre size,
(ii) inversion count (swap distance to 1234 or 4321, min), (iii) wfix.
Command: `python3 -I code/e3_dryer.py <path-to-dryerorder/cldf>`

## E4 — Candidate C toy achievable-region computation

Finite model: two arguments (agent, patient) with a verb; order distribution over {AVP, PVA, …}; case marking
with ambiguity probability; compute minimal marking information for role-recovery error ≤ ε as a function of
order entropy, by exhaustive search over small deterministic/mixed strategies. Purpose: check whether the
"achievable region" reduces to a known rate–distortion/Fano bound (expected: yes). Command: `python3 code/e4_case_order.py`

## Reporting rule
Only executed experiments are reported in 09. Finite enumeration is labelled [EXPERIMENT ONLY] unless a proof is
written in 03/11. Any change to definitions after seeing output is recorded as an exploratory change.


---

<!-- SOURCE FILE: 09_EXPERIMENT_RESULTS.md -->

# 09 — 実験結果（実行したものだけ）

環境: Python 3（標準ライブラリのみ）。乱数不使用。出力は `code/out/*.json`。

## E1 幅の階層（`python3 code/e1_width.py 9`, 約 20 秒）
| n | |Sep| (wfree=1) | |wfree≤2| | |wfix≤1| | |wfix≤2| | wfree 分布 |
|---|---:|---:|---:|---:|---|
| 4 | 22 | 24 | 8 | 24 | {1:22, 2:2} |
| 5 | 90 | 120 | 16 | 108 | {1:90, 2:30} |
| 6 | 394 | 718 | 32 | 504 | {1:394, 2:324, 3:2} |
| 7 | 1806 | 4950 | 64 | 2376 | {1:1806, 2:3144, 3:90} |
| 8 | 8558 | 37888 | 128 | 11232 | {…, 3:2432} |
| 9 | 41586 | 311704 | 256 | 53136 | {…, 3:51166, 4:10} |
- 分離可能性チェック（2413/3142 回避 ⇔ wfree=1）: n ≤ 8 で失敗 0。
- 全クラスがパターン包含で閉じている（n ≤ 9 で検査）。
- 基底（長さ ≤ 9）: wfree≤1: {2413, 3142}; wfix≤1: {213, 312}; wfix≤2: 長さ 5 の 12 個; wfree≤2: 長さ 6:2, 7:16, 8:20, 9:4（計 42; 有限性不明）。
- wfree≤2 内の単純順列数 (n=4..9): 2, 6, 44, 280, 1862, 12570。
- 追加検査: wfree≤2 は逆元で閉じない（n=6 で 2、n=7 で 88 の差）、反転・補では閉じる。

## E2 CCG ファイバー（`python3 code/e2_ccg_fibres.py`）
- gap-sign 不変性: n ≤ 7 の全 (d, T) で成立。∪_d G(d, 全規則) = Sep（n ≤ 7）。
- ファイバーサイズ（全規則）: n=4: [4,4,3,3,3,3,1,1]; 一意なのは 1234 と 4321 のみ（n ≤ 7 で常に 2 個）。
- n=4 のファイバー: /// {1234}; //\ {1243,1423,4123}; /\/ {1324,1342,3124,3412}; /\\ {1432,4132,4312}; \// {2134,2314,2341}; \/\ {2143,2431,4213,4231}; \\/ {3214,3241,3421}; \\\ {4321}.
- **Shupamem 検定（事前登録）: NO** — どの (箱, R) も 19 順序を正確に生成しない。最近接（対称差 3）は全規則・全箱で 1423, 4123, 4213 を過剰生成。
- 単一語彙で一意になる順序（rigid）は 14 個（1423, 3412, 4132, 4213 は含まれず、3214 は含まれる）。

## E2b 規則部分集合の像（探索的拡張、`python3 code/e2b_rule_classes.py 7`）
> 事前登録になかった拡張（E2 の結果を見て追加）。結果は E2c と 03 の証明で確定させた。

| R（> と < を必ず含む） | |L_n| (n=1..7) | 一致するクラス |
|---|---|---|
| {>,<}, {>,<,>B}, {>,<,<B}, {>,<,>B,<B} | 1,2,4,8,16,32,64 | Av(213,312) |
| {>,<,<B,>B×} (±>B) | 1,2,5,14,42,132,429 | **Av(213)** |
| {>,<,>B,<B×} (±<B) | 1,2,5,14,42,132,429 | Av(312) |
| {>,<,>B×} (±>B), {>,<,<B×}, {>,<,<B,<B×} | 1,2,5,13,34,89,233 | — |
| {>,<,<B×,>B×} | 1,2,6,20,70,252,924 | — |
| 全規則から調和を一つ除く | 1,2,6,21,80,322,1347 | — |
| 全 6 規則 | 1,2,6,22,90,394,1806 | Sep |

## E2c 検証（`python3 code/e2c_check_av213.py 8`）
L_n({>,<,<B,>B×}) = Av_n(213)、L_n({>,<,>B,<B×}) = Av_n(312) を n ≤ 8 で全列挙一致（1430 個 at n=8）。

## E3 Dryer 2018（`python3 -I code/e3_dryer.py <cldf>`; dryerorder@9f6b663）
- 576 言語、18 順序出現。Medeiros231 == Cinque14 == Av(213)（n=4）を確認。
- クラス別違反は 03 §3 の表。主要数値: Av(213) 違反 11 言語（8 属・6 語族、順序 1324, 2134, 2413, 4213）; Sep 違反 5 言語（3 属・2 語族、2413）; Sep 内の未出現 5 順序（2143, 2314, 3124, 3214, 3241）。
- 2413 の 5 言語: Katu（Katuic, Austro-Asiatic）, Yapese（Austronesian）, Kilivila, Teop, Drehu（Oceanic）。Yapese と Kilivila は Dryer のコードで「形容詞は動詞ではない」。
- [探索的・事後] Spearman（22 分離順序、log(1+属数) vs −量）: wfix 0.622, ファイバー 0.409, 反転数最小 0.344。

## E4 C の玩具（`python3 code/e4_case_order.py`）
m* = 1 − sqrt(ε/min(f,1−f))。全ケースで標示の運ぶ情報 ≥ Fano 下界。新しい法則ではない。


---

<!-- SOURCE FILE: 10_CANDIDATE_COMPARISON.md -->

# 10 — 候補比較と採点（100 点満点、主観的尺度。受賞・掲載確率ではない）

配点: 言語学の根本問題 30 / 説明力 25 / 数学的強さ 20 / 先行研究との差 15 / 実現可能性 10。
3 種類: **実績点**（今回の証明済み成果と確認済みデータのみ）、**条件付き点**（特定の旗艦定理と経験的検証が成功した場合）、**継続妥当性点**。

## A（語順）— 狭めた形:「規則スイッチ理論」（核 Av(213) / 周縁 Sep / 排除）
| 項目 | 実績 | 根拠 | 条件付き | 継続 |
|---|---:|---|---:|---:|
| 言語学 | 11 | Steedman と Cinque/Abels–Neeleman/Medeiros の対立を「規則一つの有無」として同一系に並べた（Cor. A.4）。U20 の左右非対称性を一つの規則に帰着 | 22 | |
| 説明力 | 9 | 名詞句（Dryer 576 言語）と 3 動詞群の 2-1-3 欠落に整合。ただし既存データの再解釈で新データの予測検証はまだ | 19 | |
| 数学 | 7 | Theorem A.3 は完全証明だが初等的（1 頁）。Prop. A.5 も初等的 | 14 | |
| 先行研究差 | 8 | 一般 n の同値は抽出範囲の文献に無い。ただし n=4 は Steedman (20) に暗黙、網羅検索未完 | 12 | |
| 実現可能性 | 8 | 次の一手（木への一般化、独立領域の事前登録検定）が具体的 | 7 | |
| **合計** | **43** | | **74** | **60** |

## B（計算能力の上限）
| 実績 19（言語学 5, 説明 3, 数学 3, 差 2, 実現 6） | 条件付き 55 | 継続 30 |
SMC ⇒ MCFG が既知。A への吸収が妥当。

## C（情報交換法則）
| 実績 11（2, 2, 1, 1, 5） | 条件付き 45 | 継続 15 |
玩具モデルは Fano の言い換え。

## D（下正則統一）— 部分評価（文献要約＋自明な観察のみ）
| 実績 5（1, 0, 1, 0, 3） | 条件付き 50（推測的） | 継続 15 |
本文未読のため新規性の余地を確定できない。

## E（反復学習）
| 実績 10（2, 1, 2, 1, 4） | 条件付き 45 | 継続 15 |
事後サンプリングの定常分布 = 事前分布（既知）。左右非対称性は対称な事前分布からは出ない（Obs. E.2）。

## F
提案しない（A の狭めた形が今回見つかった唯一の具体的な入口であり、別名で数え直すことはしない）。

## 順位
1. A（狭めた形）— 実績 43 / 条件付き 74 / 継続 60
2. B — 19 / 55 / 30（A に吸収）
3. C, E, D — いずれも継続 15

**注意**: A の条件付き 74 は依頼書の目安 80 に届かない。点数は引き上げていない。


---

<!-- SOURCE FILE: 11_FLAGSHIP_THEOREM_AND_PROOF_ATTEMPTS.md -->

# 11 — 旗艦定理の設計（最有力候補 A の狭めた形）

仮題: *One Rule Apart: Combinatory Rules, Stack Memory, and the Possible Orders of Selection Structures*
（日本語: 「規則一つの差: 組合せ規則・スタック記憶・選択構造の可能な語順」）

## 7.1-1 研究質問（言語学の何を解くのか）
U20 と動詞群の語順について競合する三つの形式理論（Steedman の CCG/分離可能性、Cinque・Abels–Neeleman の左方移動、Medeiros のスタックソート）は、どの関係にあるのか。「可能な語順」は単一の文法レベルのスイッチ（後退交差合成 <B×）と単一の記憶規律（LIFO・下から上への解釈）で同時に特徴付けられるか。さらに、そのスイッチが語順の有標性（頻度）の段階を予測するか。

## 7.1-2 対象クラス
- 証明済み: 選択連鎖（各主要部が次の主要部の投射を補部に取る; U20 の Dem>Num>A>N, 動詞群 V1>V2>…）。
- 次ラウンド: 項を伴う背骨構造 Σ_m（V_i が NP_i と V_{i+1} の投射を選択; オランダ語・ドイツ語の動詞群と交差依存）。
- 目標: 一般の選択木（項数 ≤ r）。

## 7.1-3 独立に支持される前提と循環検査
- P1（Steedman の Combinatory Projection Principle: 二項・隣接・非空の組合せ）: 外側の境界 Sep を与える。**これは表現の仮定であり、Sep を「説明」したとは主張しない**（依頼書 A の警告どおり）。
- P2（処理: 語を左から右に読み、補部がすべて解釈済みになった主要部から解釈し、未解釈の主要部は LIFO スタックに置く）: CCG 規則に言及しない処理仮定。Knuth の定理により Av(213) を与える。
- 循環検査: 文法（CCG 規則集合）と処理器（スタック）は独立に定義され、定理はその**外延の一致**を主張する。どちらかをもう一方の定義に使っていない。ただし P2 自体の独立の根拠（なぜ LIFO か）は本稿の外（Medeiros 2018 の議論、中央埋め込みの困難など）に依存する → 弱点として明記。

## 7.1-4 定理の主張
**Φ_chain** [PROVED IN THIS RUN — Theorem A.3, Cor. A.4]:
∀n ≥ 1: L_n({>,<}) = Av_n(213,312) ⊂ L_n({>,<,<B,>B×}) = Av_n(213) = Stack_n^{↑} ⊂ L_n(all) = Sep_n,
ここで Stack_n^{↑} は単一スタックで解釈順 n, n−1, …, 1 に整列できる語順。各包含は n ≥ 3 で真。

**Φ_tree** [CONJECTURE]: ∀ 選択木 τ（項数 ≤ r）: L_τ(R_core^{(r)}) = Stack_τ^{↑}（後順序と両立する解釈順へ単一スタックで整列可能な線形化。poset に対するスタックソートの既存理論と接続）。ここで R_core^{(r)} は次数 ≤ r の一般化合成を含み <B× を含まない規則集合。

**Φ_grade** [CONJECTURE]: ∀π ∈ L(all): min #(<B× 節点) over derivations of π = Stack 解釈器に「スタック最上段以外からの取り出し」を許したときの最小取り出し回数。
（E5: 連鎖での最小 <B× 数の分布は n=5: 42/44/4, n=6: 132/209/52/1, n=7: 429/924/418/35。213 出現数の関数ではない。）

**Φ_B (A–B 接続)** [CONJECTURE]: Σ_m 上で R_core は交差依存の語順 NP_1…NP_m V_1…V_m を生成し、動詞部分に 213 を含む語順を生成しない。すなわち「核」は非文脈自由（交差依存）を含みつつ 213 を排除する。

## 7.1-5 証明戦略（二つ）
1. **根での分解の一般化**: 連鎖の証明（π = σ 1 τ, σ > τ）を、木の根 h の位置と各子部分木のブロック構造の制約へ一般化し、帰納で ⊇ を示す。⊆ は「<B× を使わなければ、ある主要部が自分より下位の未完成主要部を『跨いで』待つ配置（スタックの非 LIFO アクセス）が生じない」ことを、連鎖の証明と同じ「右端スラッシュ列の符号変化」論法で示す。
2. **シミュレーション**: S&S §4 のシフト還元正規形の導出を、スタック解釈器の実行列に写す。<B× 節点 ↔ 非 LIFO 取り出し、それ以外の規則 ↔ LIFO 操作、を節点単位で対応させる（Φ_grade も同時に得る）。

## 7.1-6 最小の技術的急所（次ラウンドで解く一つの命題）
**Proposition N1.** Σ_m（V_i が NP_i と V_{i+1}P を選択）を Steedman のオランダ語分析の範疇で定式化したとき、L_{Σ_m}({>,<,<B,>B×} + 次数 2 の合成) を決定し、(a) 交差依存語順を含むか、(b) 動詞への制限が Av(213) に入るか、を証明せよ。
（これが偽なら Φ_tree は連鎖を超えて成り立たない可能性が高い。）

## 7.1-7 最も危険な反例（実際に構成したもの）
1. **データ: Dryer の 2413**（Num-N-Dem-A; Katu, Yapese, Kilivila, Teop, Drehu）。Yapese と Kilivila は Dryer 自身のコードで形容詞が非動詞。形容詞が同じ NOD の A なら Sep の外側境界が崩れ、CCG そのものが表現として不適になる。
2. **分析依存性: オランダ語 3 動詞群**。Barbiers–Bennis–Dros-Hendriks は 1-3-2 と 3-1-2 を「非動詞的な 3」を含む昇順と分析し、真の動詞群は 1-2-3 と 3-2-1 だけとする。この分析が正しければ、3 動詞群の「213 欠落」は Av(213) の支持ではなく、別 NOD の混入の問題になる。
3. **頻度の逆転**: 3 動詞群では 2-3-1（tier 0）は特定の動詞型に限られ稀、3-1-2（tier 1）は一般的とされる（文献要約）。tier に基づく頻度予測（E6）は名詞句では単調だが、動詞群ではこの記述と衝突しうる。
4. **言語内変異: Shupamem**。純モデルは 19 順序を表現できない（E2）。語彙素性が必要。

修正版（破れた場合）: (1) が確定すれば「外側境界 = Sep」を捨て、「核 Av(213) + 周縁（交差規則の追加・外置）」の二層に縮小。(2)(3) が確定すれば、動詞群では核を Mirror（交差合成なし）に置き、領域ごとに核の位置が変わる理由（範疇変化のコスト）を独立に要する。

## 7.1-8 既知結果との差
S&S 2021 は「全規則 ⇒ Sep」。Medeiros は「スタック ⇒ Av(231 of base)」。Cinque 2005 は 14 順序の移動導出。本稿は **規則部分集合 ↔ 古典的順列クラスの完全な対応表（一般 n）と、文法スイッチ ↔ 記憶規律の同値**を与える。n=4 の事例は Steedman の (20) の注記に暗黙に含まれる（明示はない）。

## 7.1-9 経験的予測（競合説明と異なる観測、二領域以上）
- **予測 1（硬い）**: 任意の選択連鎖領域で、Av(213) の外の中立語順は Sep の中に入る（例外は <B× を要する分離順序であり、非分離ではない）。競合: Medeiros/Cinque は Av(213) の外を一律に排除（例外の構造を予測しない）、Steedman は Sep 内を区別しない。現データ: 名詞句 3/4、4 動詞群 3/3。
- **予測 2（段階）**: 頻度・確認度は tier0（交差合成なし）> tier1（>B× のみ）> tier2（<B× を要す）> tier3（非分離、不在）。名詞句（Dryer）: 言語数平均 60.0 > 14.2 > 0.75、tier3 は 2.5（2413 のみ）。**事後的な観察**なので、独立領域で事前登録して検証する。候補領域: (a) 動詞群（4 動詞; Abels 2016, Wurmbrand のサーベイ）、(b) 接辞順序とミラー原理（Voice < Aspect < Tense < Mood 等の作用域階層に対する接辞の並び）、(c) 助動詞連鎖、(d) 副詞階層。

## 7.1-10 反証条件（自説を捨てる条件）
- F1: NOD に争いのない非分離の中立語順が 2 語族以上で確認される → Sep 外側境界と CCG 表現を捨てる。
- F2: 事前登録した独立領域で tier2 が tier1 より稀でない → 段階予測を捨てる。
- F3: Proposition N1 が否定的（核が交差依存を含まない、または動詞部分で 213 を許す）→ 連鎖限定の結果に格下げ。
- F4: 同値が既に公刊されている → 新規性を失い、技術ノートに格下げ。


---

<!-- SOURCE FILE: 12_ADVERSARIAL_AUDIT.md -->

# 12 — 敵対的監査（自己監査。独立査読ではない）

## 12.1 POS Round 1–5 の教訓に照らした検査
| 教訓 | 今回の該当 | 判定 |
|---|---|---|
| 正しい構造を与えれば正しい構造を使う、を創発と呼ばない | Theorem A.3 は「NOD（選択連鎖）を与えた上での」線形化クラス。NOD の正しさは仮定 | 明記済み。説明ではなく表現の定理と位置付けた |
| 誤った候補を定義で禁止してデータが否定したと言わない | <B× を除いたクラスが Cinque 14 に一致するのは「定義で除いた」結果。データが <B× を否定したとは言っていない | OK。ただし tier 頻度（E6）は事後的観察と明記 |
| 玩具と自然言語の区別 | 純一階 CCG は Steedman の実際の分析（素性・型上昇）より弱い。Shupamem で純モデルは失敗 | 明記（03 §4） |
| 近道を競合に入れる | 競合: Mirror（固定階層）、Medeiros、Cinque、TAG 連鎖、swap 距離（頻度）、wfix 相関 | E3/E6 で比較。swap 距離との比較は文献のみ |
| 定数差を漸近分離と誇張しない | 該当なし（計数は厳密） | OK |
| 整合 ≠ 唯一 ≠ 最小 | Av(213) は名詞句データに整合するが唯一ではない（Cinque, Medeiros, CCG−<B× が同じ集合を与える＝それが主張） | OK |
| 要旨だけで差を確定しない | Medeiros・Cinque 2025・Huang 2009 などは要旨のみ。新規性は [UNVERIFIED] と表示 | OK |
| 注釈を学習者に与えない | 学習モデルは今回使っていない | 該当なし |
| データを見てから基準を変えた場合の明記 | E2b, E5, E6 は事後追加（09 で明記）。Dryer の集計は E2b の前に見ている | 明記済み |

## 12.2 三つの視点

### 言語学者（実証・説明力）
- 強み: 三つの理論を一つの数学的地図に載せた。U20 の非対称性（前置は 1234 のみ、後置は 6 中 5 が可）が Av(213) から直接出る（n=4 で前置順序 6 つのうち Av(213) に入るのは 1234 だけ、後置 6 つのうち 4213 以外の 5 つ）。
- 弱点: 「説明」はまだ再記述の段階。なぜ <B× が無標でないのかに独立の理由がない（処理側の LIFO 仮定に移しただけ）。NOD を選択連鎖とすること自体がカートグラフィー的仮定で、形容詞を付加詞とみる分析では連鎖にならない。

### 数理言語学者（証明・新規性）
- 証明は短く正しいと判断（n ≤ 8 の全列挙で検証）。ただし数学的深さは小さい。Catalan/Schröder/Fibonacci/中心二項の出現は「規則集合の格子 → 古典的順列クラス」という対応表として美しいが、個々は初等的。
- 新規性: n=4 は Steedman の表に暗黙。一般 n・Medeiros 同値は文献に見当たらないが網羅検索していない。後続（2021–2026）の CCG と語順の論文、Medeiros の 2021 lingbuzz 全文、Abels 2016 の全文を読む必要がある。
- wfree（A2）は SCFG 二値化の fan-out と同型の可能性が高く、新規性を主張しない（主張していない）。

### 批判的な類型論者（サンプリングと分析）
- Dryer の 576 言語は 1 言語 1 優勢順序。属・語族での重複を数えたが、系統・地域の統制は不十分（属トークン数のみ）。
- tier 頻度（E6）は**同じデータを見た後の**分割であり検証ではない。しかも 4 要素では tier1 が 6 順序、tier2 が 8 順序しかなく、個々の順序の地域的偏り（例: 2431 Num-N-A-Dem は特定地域に集中）で平均が大きく動く。
- 2413 の 5 言語の分析は文法書に当たらないと決着しない。Steedman の却下を受け入れるのも Dryer のコードを受け入れるのも、どちらも現時点では早計。
- 動詞群のデータは分析依存（Barbiers et al. の非動詞的 3）。

## 12.3 撤回・修正
- 03 の Corollary A.2 の「一意ファイバーは定数 d のみ（一般 n）」は証明の細部を書いていない → [CONDITIONAL] のまま。
- 撤回した主張はなし（誤りと判明したものはない）。失敗ルートは 03 §5、05、07 に残した。


---

<!-- SOURCE FILE: 13_FINAL_VERDICT.md -->

# 13 — 最終判定（Round 1）

## 判定
- **プロジェクト全体の当初目標（チョムスキー階層級の新しい数学的法則）: 今回の証拠では NO-GO。** そのような法則の具体的な候補は見つかっていない。成功を演出しない。
- **候補 A を狭めた形（「規則一つの差」: 核 Av(213) / 周縁 Sep / 排除）: CONDITIONAL GO（1 ラウンド限定）。** 旗艦成功時の条件付き点 74 は目安 80 に届かない。点数は引き上げない。
- B: NO-GO（単独）、A の木への一般化に吸収。C, D, E: NO-GO（今回の範囲）。D は部分評価のみ。

## CONDITIONAL GO の条件（どれか一つでも満たせなければ NO-GO に落とす）
1. **新規性の確認**: Steedman 2020 の残り 2.5 万字、Stanojević–Steedman 2021 以降の後続論文、Medeiros 2021 (lingbuzz 006229) 全文、Abels 2016 全文を読み、「規則部分集合 ↔ Av(213)/Av(312)/Av(213,312)（一般 n）」と「CCG−<B× ≡ 単一スタック」の同値が未公刊であることを確認する。
2. **Proposition N1**（項を伴う背骨構造への一般化）を証明または反証する。核が交差依存を含み、かつ動詞部分で 213 を排除することが示せれば、A と B を結ぶ非自明な定理になる。
3. **独立領域の事前登録検定**を一つ実施する（接辞順序・助動詞連鎖・4 動詞群のいずれか）。予測 1（Av(213) の例外は分離可能）と予測 2（tier の単調減少）を、データを見る前に固定する。

## 何が証明され、何が反証され、何が既知と判明したか
- 証明（今回）: Lemma A.1（gap-sign 不変性）、Theorem A.3（規則部分集合 ↔ Av(213,312), Av(213), Av(312)、全規則 Sep は既知）、Cor. A.4（CCG−<B× = 単一スタック下向き整列 = Av(213)、n=4 で Cinque 14）、Prop. A.5（固定階層 block-degree ≤ k のパターン基底）、Prop. C.1（自明）、Obs. E.2（対称な事前分布から非対称性は出ない）。
- 反証: 純一階 CCG の「言語内の箱閉包則」は Shupamem で偽（E2）。「rigid（一意順序）＝ 可能順序」案は失敗。
- 既知と判明: 分離可能 ⇔ CCG（S&S 2021）、Medeiros = Cinque 14（計算で再確認）、SMC ⇒ MCFG、反復学習の定常分布 = 事前分布、語順–語構造のトレードオフ（Koplenig 2017）。wfree は SCFG 二値化 fan-out と同型の可能性が高い。
- 実験のみ: 幅の階層の計数と基底、規則部分集合の計数列（Fibonacci, 中心二項, 1,2,6,21,80,322,1347）、最小 <B× 数の分布、Dryer での tier 頻度（事後）。

## TCS #1 との比較（現時点・条件付き）
- 数学の一般性・完成度: TCS #1（査読中の完成論文、一般定理と多項式時間再構成）が圧倒的に上。今回の定理は 1 頁の初等的証明。
- 言語学的射程: 今回の方向は U20・動詞群・三理論の関係という言語学の中心的論争に直接触れる点で、条件が満たされれば TCS #1 より広い。ただし現時点では未証明の構想と未検証の予測が大半で、**同列の実績として比べない**。

## 保存先・回収方法
00_PROGRESS.md と最終報告を参照（push は権限拒否のためローカル commit のみ。bundle/ZIP/統合版を添付）。


---

<!-- SOURCE FILE: 14_NEXT_PROMPT.md -->

# 14 — 次ラウンド依頼書（案。使うかどうかは著者が判断）

# Project #2 Round 2 — "One Rule Apart"：選択構造の語順と後退交差合成

## 0. ミッション
Round 1 で得た Theorem A.3（純一階 CCG の規則部分集合 ↔ 古典的順列クラス; 特に CCG−<B× = Av(213) = Cinque 14 = 単一スタック整列）を出発点に、次の三つの急所だけを解く。結果が否定的なら NO-GO を宣言してよい。成功を演出しない。

## 1. GitHub
- 基点: ブランチ `project2/possible-human-grammars-research`（Round 1 はローカル commit のみ。著者が bundle から push した場合はそのリモート HEAD。`git ls-remote` で確認）。
- 作業フォルダ: `research/project2-possible-human-grammars/round2-one-rule-apart/`。最初に `00_PROGRESS.md` を commit/push、以後小さく commit/push。push 不可ならローカル commit + bundle（`git bundle verify`, `list-heads`）+ ZIP + 統合 Markdown。
- main・他ブランチ・既存論文は変更しない。PR・マージ・force push・投稿をしない。

## 2. 急所 1: 新規性の確定（最初に行う）
以下の本文を読み、Round 1 の Theorem A.3 / Cor. A.4 が既出かを判定する。既出なら直ちに報告し、残りの計画を縮小する。
- Steedman 2020（Language 96(3)）全文（特に §5 の (20) と脚注）、Stanojević & Steedman 2021 全文、2021–2026 の引用論文（Google Scholar の被引用一覧）。
- Medeiros 2018 (ULTRA), 2021 (lingbuzz 006229), Nordlyd の Stack-Sorting Grammar 全文。
- Abels 2016（Germanic verb cluster）, Abels & Neeleman 2012。
- 「poset stack-sorting」系（arXiv 2310.02512 など）。

## 3. 急所 2: Proposition N1（木への一般化の最小ケース）
項を伴う背骨構造 Σ_m（V_i が NP_i と V_{i+1}P を選択）を、Steedman のオランダ語交差依存の分析に沿った範疇で厳密に定義し（定義を先に固定して commit）、
(a) L_{Σ_m}({>,<,<B,>B×} + 次数 2 合成) が交差依存語順 NP_1…NP_m V_1…V_m を含むか、
(b) 動詞への制限が Av(213) に入るか、
(c) 全規則で動詞への制限が Sep に入るか、
を証明せよ。m ≤ 5 の全列挙で先に予想を立て、その後一般証明。gap-sign 不変性（Lemma A.1）が多項範疇でどう壊れるかを最初に調べよ。

## 4. 急所 3: 独立領域の事前登録検定
データを見る前に、領域・単位・NOD（命令順序）・語順の判定基準・統計（属単位、語族単位）を `PREREG.md` に固定して commit する。候補:
- 接辞順序とミラー原理（Voice/Aspect/Tense/Mood 等の作用域階層に対する接辞連鎖; 公開データベースの有無とライセンスを確認）。
- 4 動詞群（Abels 2016 の表、Wurmbrand のサーベイ）— ただし Steedman が既に使ったデータなので「再現」と「新規検証」を区別する。
予測 1: Av(213) の外の中立語順は Sep に入る。予測 2: tier0 > tier1 > tier2 > tier3 の頻度単調性。反証条件は Round 1 の 11 §7.1-10 を引き継ぐ。

## 5. 任意: Φ_grade
連鎖で「最小 <B× 数」＝「非 LIFO 取り出し最小回数」かを n ≤ 8 で検査し、成り立てば証明を試みる。Round 1 の分布（n=7: 429/924/418/35）を出発点にする。

## 6. 成果ラベルと最終回答
[KNOWN]/[PROVED IN THIS RUN]/[CONDITIONAL]/[COUNTEREXAMPLE]/[EXPERIMENT ONLY]/[CONJECTURE]/[UNVERIFIED]/[FAILED ROUTE] を全主張に付ける。最終回答は日本語。GO/CONDITIONAL GO/NO-GO を、新規性・N1・事前登録検定の三条件で判定する。


---

<!-- SOURCE FILE: code/README.md -->

# code/ — Round 1 experiments

Python 3, standard library only. Deterministic. Run from `round1-discovery/`.

| Script | What | Command | Output |
|---|---|---|---|
| `e1_width.py` | width hierarchy wfree / wfix, counts, bases, closure, simple perms | `python3 code/e1_width.py 9` (~20 s) | `out/e1_width_n9.json` |
| `e2_ccg_fibres.py` | pure first-order CCG over a chain: gap-sign invariance, fibres, Shupamem test, rigid orders | `python3 code/e2_ccg_fibres.py` | `out/e2_ccg_fibres.json` |
| `e2b_rule_classes.py` | image of every rule set R ⊇ {>,<}, compared with classical classes (exploratory, added after E2) | `python3 code/e2b_rule_classes.py 7` | `out/e2b_rule_classes.json` |
| `e2c_check_av213.py` | verifies L_n({>,<,<B,>Bx}) = Av(213), L_n({>,<,>B,<Bx}) = Av(312) | `python3 code/e2c_check_av213.py 8` | stdout |
| `e3_dryer.py` | Dryer (2018) Table 1 vs classes | `python3 -I code/e3_dryer.py <dryerorder/cldf>` | `out/e3_dryer.json` |
| `e4_case_order.py` | candidate C toy model | `python3 code/e4_case_order.py` | stdout |
| `e5_min_bx.py` | min #<Bx per separable order (exploratory) | `python3 code/e5_min_bx.py` | `out/e5_min_bx.json` |
| `e6_tiers.py` | rule tiers vs Dryer counts (exploratory, post hoc) | `python3 -I code/e6_tiers.py <dryerorder/cldf>` | `out/e6_tiers.json` |

## Data
Dryer (2018) via `https://github.com/cldf-datasets/dryerorder` at commit `9f6b663745555e343239935543387c9f81328890` (CC-BY-4.0;
cite Dryer, M. S. 2018, On the order of demonstrative, numeral, adjective, and noun, Language 94(4):798–833).
The dataset itself is **not** redistributed here; only aggregate counts (and, for the five Num-N-Dem-A languages, names and
Dryer's own codings) are stored in `out/`. To reproduce: `git clone https://github.com/cldf-datasets/dryerorder && git -C dryerorder checkout 9f6b663`.

Shupamem orders (Nchare 2012) and Cinque's 14 are taken from Steedman (2020) as reported there (letters a–x), hard-coded in the scripts.
