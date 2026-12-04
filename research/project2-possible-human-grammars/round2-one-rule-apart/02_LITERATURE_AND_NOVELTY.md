# 02 — 一次文献・新規性監査（Round 2; 検索日 2026-12-04）

凡例: 本文 = ツール抽出で主要節を読んだ; [ABSTRACT ONLY]; [UNAVAILABLE]。逐語引用はしない。頁は抽出に現れたものだけ。

| 文献 | 状況 | 示したこと（本研究に関係する部分） | 今回との差 / 新規性への影響 |
|---|---|---|---|
| Steedman 2020, Language 96(3):618–660, doi:10.1353/lan.2020.0043 | 本文 10 万字（Round 1）、残り 2.5 万字は未読 | 分離可能性の普遍性。§5 (20) の導出注記で <B× を使う順序は e,f,h,i,m,q,u,v（Round 1 抽出）。語順交替の制御は語彙のスラッシュ型による | n=4 の「<B× 除外 = Cinque 14」は表に暗黙。一般 n・Av(213)・Catalan の明示なし（抽出範囲） |
| Stanojević & Steedman 2021, CL 47(1):9–42 | 本文（Round 1） + 検索要約 | CCG 導出 ↔ separating tree、Sep の全体（Thm 1–3）。§2.3: Cinque 型の固定語順は**語彙のスラッシュ型**（× = 交差合成のみ, ★ = 適用のみ）で交替を排除できる | 規則**部分集合**ごとのクラス（Av(213,312), Av(213), Av(312) 等）と Catalan は述べていない（確認範囲）。語彙スラッシュ型での制御と、規則一つの全体的除外は別の仕組み |
| Stanojević 2025 講演資料（GdR LIFT, "Linguistic Universals in Grammars and Language Models"） | 検索要約 | CCG 木 ↔ separating tree ↔ 分離順列 | 同上。後続でも規則部分集合の対応は見当たらず |
| Schiffer 学位論文（Leipzig, CCG の生成能力） | 検索要約 | Stanojević の結果を CCG と LTAG の依存木クラスの分離に利用 | B 側の背景 |
| Steedman 2022, "Combinatory Categorial Grammar"（moravcsik2.pdf） | 検索要約 | 前進・後退交差合成の型スキーマ（× スラッシュ型付き） | 06 の規則定義の参照 |
| Bose, Buss & Lubiw 1998; Shapiro & Stephens 1991 | 二次（Wikipedia） | separating tree、正規形（同符号の親子を禁じる） | **[KNOWN]**: 03 の Lemma 2.3（separating tree = 分解木の二分細分化） |
| arXiv 1904.04904（Separable Arnold snakes）Prop. 4.13–4.14 | 本文抜粋 | 分離順列の二分分解と二分 separating tree の全単射 | **[KNOWN]**: Lemma 2.3 と同内容。A1 の新しさは費用の局所性と公式だけ |
| Albert & Atkinson 2005（substitution decomposition）; arXiv 1204.0797; arXiv math/0611679 | 抜粋 | 分解木の一意性、expanded decomposition tree | [KNOWN] |
| Knuth（stack-sorting ⇔ Av(231)）; West 1990 | 二次 | 既知 | 05 の 2×2 表の基礎 |
| Nguyen & Sack 2023, *Poset Associahedra and Stack-sorting*, arXiv 2310.02512; Sack 2024 UCLA 学位論文 | [ABSTRACT ONLY] | broom poset の poset associahedron の h-ベクトルを stack-sorting で解釈 | 選択木（poset）上の「整列」とは別の問題（多面体の h-ベクトル）。Φ_tree の既知結果ではない |
| Medeiros 2018 ULTRA（Front. Psychol. 9:155）; 2021 lingbuzz 006229; Stack-Sorting Grammar（Nordlyd） | [ABSTRACT ONLY] | 中立語順 = 基底順序の 231 回避（単一スタック）、パーサとしての UG、産出の予測モジュール | 05 の「理解・下→上 = Av(213)」は Medeiros の提案の言い換え。産出側の 2×2 表を明示したかは未確認 |
| Cinque 2005; Abels & Neeleman 2012; Abels 2016; Cinque 2025 | [ABSTRACT ONLY] | 14 順序の移動導出、左右非対称性 | Round 1 から変化なし |
| Dryer 2018 + CLDF dryerorder @9f6b663 | データ本体 | 576 言語、101 語族、230 属（Round 2 で独立再集計し一致） | 10 |
| Mosel & Thiesen 2007, *The Teop sketch grammar* (ms., Kiel) | 本文抽出（§3.3, 5.2.3, 7.4, 7.9, 7.13, 7.18; 頁番号なし） | 数詞句・形容詞句は同格の句（独自の冠詞・一致・分離可能） | 07 |
| Jensen 1977 Yapese; Senft 1986 Kilivila; Costello 1969 Katu; Tryon 1967/68 Dehu | [UNAVAILABLE] | — | 07 |
| Nchare 2012（Shupamem） | [UNAVAILABLE] | — | 07 |
| Barbiers, Bennis & Dros-Hendriks 2017 (Linguistic Variation); Dros-Hendriks 学位論文 | [ABSTRACT ONLY] | 3 動詞群で 2-1-3 のみ不在（SAND） | PREREG で既知と宣言 |
| UD treebanks（German-GSD/HDT/PUD, Dutch-Alpino/LassySmall, Afrikaans-AfriBooms）, CC BY-SA 3.0/4.0 | データ本体 | — | 10（集計のみ保存） |
| Ferrer-i-Cancho ら（swap distance; arXiv 2404.14192, 2604.01938, 2604.26726） | [ABSTRACT ONLY] | swap 距離最小化 | 10 の競合モデル |
| Griffiths & Kalish 2007; Kirby, Dowman & Griffiths 2007 | 要約（Round 1） | — | 使用せず |

## 新規性判定（Round 2）
| 結果 | 正しさ | 新規性 |
|---|---|---|
| Thm A.3(2)（CCG−<B× = Av(213), 一般 n） | 証明済み（Round 1, 再監査） | 抽出範囲の文献に明示なし。n=4 は Steedman (20) に暗黙。S&S は語彙スラッシュ型で制御し規則部分集合のクラスを述べない → **[UNVERIFIED, likely new as a statement]** |
| A1（c の公式） | 証明済み | 構造（Lemma 2.3）は既知。費用の公式は CCG 固有で文献に見当たらない → 新規だが数学的に小さい |
| A2（GF, C_k 非遺伝性） | 証明・計算済み | 見当たらない。小さい |
| Thm N1a/b/c, Thm C（Σ_m） | 証明済み（簡約モデル） | 「同じ規則系が交差依存を生成し、動詞語順を Av(213) に制限する」という組合せの明示は見当たらない → **[UNVERIFIED, likely new]**。交差依存の生成自体は既知 |
| 2×2 表（理解/産出 × 方向） | Knuth からの系 | Medeiros の議論に含まれる可能性が高い → 新規性を主張しない |
| B1（独立処理器 = c）の否定 | 計算（n ≤ 7） | 否定的結果。新規性は問わない |
