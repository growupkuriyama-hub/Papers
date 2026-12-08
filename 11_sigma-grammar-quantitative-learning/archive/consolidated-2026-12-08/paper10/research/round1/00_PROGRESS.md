# 論文10 Round 1 — 進捗チェックポイント

追記方式。旧記録は消さない。

## 2026-12-05 21:50 JST — 開始

- 目的：論文10（木文法 × 有限代数型付け）の代表木上界・特徴データ移送・学習者一般の指数下界を証明し、`main.tex` を改訂する（依頼書 Round 1）。
- リポジトリ：`growupkuriyama-hub/Papers`、作業ブランチ `10/claude-research-round1-2026-12-05`（ローカルで main から作成）。
- 基点：`main` HEAD = `5650967c931528ff4e1b2e71df46ddaf807884fc`（`git ls-remote` で実測、依頼書記載と一致）。`main.tex` blob = `a528da1c56e85f02f4bce1dde6540d731b64733c`（一致）。
- リモートに専用ブランチは存在しなかった（`git ls-remote` 実測）。
- 権限：clone（読み取り）は成功。GitHub への push 用アクセス付与（add_repo, push）は環境の権限判定で **拒否**。迂回しない。push は行えない前提で、ローカル commit + `git bundle` + 回収 ZIP + 統合 Markdown を早期から作る。
- 環境：python3, pdflatex, latexmk, bibtex あり。
- 現在の状態：論文10の全4ファイルを読了。
- 次の最小作業：02_DEFINITIONS.md（定義の確定）→ Part A の監査。

## 2026-12-05 22:10 JST — 中間〜終盤
- 22:00 までに：01 文献監査、02 定義、03 Part A（Theorem A, D）、04 Part B、05 Part C、06 Part D、07 実験、08 自己査読、THEOREM_LEDGER をそれぞれ commit（ローカル）。
- main.tex 全面改訂、latexmk 成功（10 頁、未定義参照なし、軽微な overfull 3 件 ≤ 11pt）。
- push：`git push` は proxy が 403（"not in this session's authorized repository set"）。再試行・迂回はしない。
- 状態：数学的作業は完了。残り：README/PLAN/PROGRESS 更新（済）、FULL.md、bundle、ZIP、VERIFICATION。

## 2026-12-05 22:30 JST — Round 1b
- push 権限が付与され、main を 451fb66 に fast-forward、研究ブランチも push（ls-remote で一致を確認）。
- 原稿に Prop 3.8 / Example 4.7 / Remark 5.6 / 表1 を追加、Open Problem 7.1 を精密化。12頁、警告なし。
- 次：Open Problem 7.1(a)（Σ={a,b,f}、h_∧ のデータ量）の研究。

## 2026-12-05 22:45 JST — Open Problem 7.1(a) を否定的に解決（証明は本文へ統合中）
- Σ'={a,b,f}、h_∧ でも学習者一般の指数下界が成立する族を発見：L_0={b}、L_k={f(f(u,v),b) : u,v∈L_{k−1}} ∪ {f(u,a) : u∈L_{k−1}}。
- 役割（level-k / inner-k / marker a / marker b）が文脈から一意に決まるので L_n は型なしで代入可能。β_n（サイズ 2^{n+2}−3）が唯一の値1の木。θ = 4n−1。
- 計算確認（tools/exp_marker.py）：n≤4 全列挙で代入可能性、L_n^- ∉ 𝒞_{h⊕}（n≥2）、学習器による再構成、n≤12 で θ・τ の閉形式。

## 2026-12-05 23:00 JST — Round 1c 完了
- 本文 §5.2（Remark 5.6, Lemma 5.7, 5.8, Theorem 5.9, Corollary 5.10）、表・要旨・導入・関連研究・Open Problem 7.1 を更新。14 頁、警告なし。
- 次：一般 marker 補題（2 元 observer の学習データ二分法）。

## 2026-12-05 23:20 JST — Open Problem 7.1 を {a,b,f} で解決（本文へ統合中）
- 役割補題（role lemma）：RTG が (D') 規則の右辺がすべて相異なる（ボトムアップ決定性）かつ (R) 同じ左辺・同じ記号の二規則は2箇所以上の引数で異なる、を満たせば L(G) は型なしで代入可能（0-可逆性に類似）。ランダム検証 723 文法で反例 0。
- 非 affine の 8 演算は対称性（文字交換＋値否定、鏡映）で AND / NAND / x∧¬y の 3 軌道。各基本族を設計し、全 8 演算で：役割条件、代入可能性（n≤4 全列挙）、唯一の稀値木（2^{n+2}−3）、θ ≤ 8n を確認。
- 帰結：Σ'={a,b,f}、h(a)≠h(b) の 2 元 observer について、学習データ多項式 ⇔ f が affine ⇔ 代表長多項式。

## 2026-12-05 23:40 JST — Round 1d 完了
- Lem 5.11（役割補題）、Thm 5.13（データ二分法）、Cor 5.14 を本文に追加。16 頁、警告なし。判定 GO。

## 2026-12-05 22:45 JST — 任意署名の 2 元二分法（本文へ統合中）
- 一般構成：非 affine 演算の二引数制限（他の引数は基底項 γ_l）、値 0/1 の基底項 κ_0, κ_1 を marker に、底のレベル木を高い稀値木 β_J（全 marker・固定引数より高い）にする。基底項の部分項ごとに単一規則の非終端 K_s を置く。非 K 非終端の木はすべて β_J より高いので (D) が保たれ、(R) は基本族と同じ。
- 検証：手選び 4 署名（MAJ3＋NOT、葉 1 つ＋const0＋NAND、OR＋NOT、三項 x∧¬y⊕z）で n≤3、ランダムな全射・非 affine の 2 元代数 230 個で n≤2：役割条件、唯一の稀値木、代入可能性、θ 線形、τ 倍増。

## 2026-12-05 22:55 JST — Round 1e 完了
- §5.4（Theorem 5.15, Corollary 5.16）を本文に追加、要旨・導入・表・関連研究・限界・Open 7.1 を更新。17 頁、警告なし。判定 GO。

## 2026-12-05 23:05 JST — 文献確認
- 役割補題は 0-可逆木オートマトン（Sakakibara 1992; López–Sempere–García 2004）の既知の性質に当たると判断。本文 Remark 5.12 で帰属し priority claim から除外。番号が 1 つずれた（Thm 5.13/5.15, Cor 5.14/5.16）。

## 2026-12-05 23:30 JST — Round 1f 完了
- §5.5（Def 5.17, Thm 5.18, Cor 5.19）を本文に追加。Open 7.1 を「P を持たない ⇒ conjunctive context?」に更新。19 頁、警告なし。
- 検査コードの列挙上限の不具合を修正し Round 1e の結果を厳密に再確認（07）。

## 2026-12-05 23:50 JST — Round 1g 完了（Open 7.1 の推進）
- 本文：§3.4（Def 3.9, Thm 3.10, Prop 3.11）、Def 5.17 の相対版と Thm 5.18 の拡張、§5.6（Prop 5.20, 5.21）、Open 7.1 更新。21 頁、警告なし。
- 撤回した中間不変量（κ, κ*）を 03, 07 に記録。

## 2026-12-06 00:30 JST — Round 1h 完了
- Prop 3.12, Thm 3.13 を追加。Σ_3 の完全分類（Thm 5.21）。Open 7.1 更新。22 頁、警告なし。
