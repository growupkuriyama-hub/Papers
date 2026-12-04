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
