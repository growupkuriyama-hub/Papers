# 00 PROGRESS — Project #2：刺激の貧困（POS）の数学的理論

## 状態（2026-12-04 07:10–JST 開始）

| 項目 | 値 |
|---|---|
| 参照元 | `growupkuriyama-hub/papers` の `main` HEAD `04b687c40cabd6afaed7520426af65a8aa0ff37d`（2026-12-03 13:31 UTC） |
| 作業ブランチ | `project2/poverty-of-stimulus-research`（**ローカルのみ**） |
| 保存ディレクトリ | `research/project2-poverty-of-stimulus/` |
| 既存の同名ブランチ | リモートに無し（`git ls-remote` で確認、2026-12-03 22:14 UTC） |
| 参照した過去ブランチ | `project2/claude-strategy-review`（f161d5f）、`project2/hierarchical-observation-research`（3c2dc27） |

## 保存状況（重要）

- **GitHub への push はできていない。** このセッションでは `add_repo(access: push)` が権限分類器により拒否され、読み取り（匿名 clone）のみが許可された。push に成功したとは主張しない。
- 代替保存：(1) ローカルのブランチに小さな単位で commit（SHA は本ファイル末尾の表に記録）、(2) claude.ai の Project「TCS」に `claude/project2-pos/` として節目で保存、(3) 最終成果物をファイルとして会話に送付。
- 著者が push する場合の手順：送付した `project2-pos-research.bundle`（git bundle）または ZIP を取り込み、`git push origin project2/poverty-of-stimulus-research`。

## 取得できた資料

- 一次文献（本文を読めた範囲）：Legate & Yang 2002（頻度の数値、p.154–158）、Perfors–Tenenbaum–Regier 2011（§2.3, Table 2, p.313–321 の前半 100k 文字）、Hsu & Chater 2010（abstract と要旨）、Ahuja et al. 2025 TACL（abstract・序論）、Yedetore et al. 2023（abstract・序論）、Clark & Eyraud 2007（abstract）、Berwick et al. 2011（abstract）、Hsu et al. 2017（abstract）。詳細は `01_POS_PROBLEM_AND_LITERATURE.md`。
- CHILDES 本体：**未取得**（ネットワーク許可外）。コーパス頻度は既存論文の報告値のみを引用。

## 探索の結果（要約）

- 旗艦の答え（限定版）：英語の助動詞前置について、POS は数学的に二つの独立な問題に分解される。
  - (I) 形の選択（主節助動詞 H か最初の助動詞 L か）：診断例のない入力は、平叙文をいくら含んでも H と L を全く区別しない（命題 N、定理 C）。必要な事前制約は「タイブレーク」だけだが、それは消去できない。しかも L は弱等価な別文法上の構造依存規則なので（命題 R）、制約の中身は「構造依存性」一般ではなく構成素の選択である。
  - (II) 一般化の有無（H か、複雑主語の疑問文を禁ずる制限 C か）：診断例の不在は証拠になり、その強さは閉じた式 Φ(m) = Σ_{j<m} log(1 + A/(B+j)) で決まる（定理 E）。必要な事前バイアスは b* ≈ A·ln(1 + ln(1/δ)/(K ρ_Q))。用法を構文間で結合する学習器では、間接証拠（複雑主語の平叙文）が増えるほど不在の罰則が増える。
- 判定：**方向転換**（数理言語学の旗艦としてではなく、認知科学向けの「理論＋事前登録実験」論文として条件付きで継続）。点数は `11_SCORING_AND_DECISION.md`。

## 次にすべき最小の作業

1. 著者が push 権限のある環境で bundle を取り込み、リモートの SHA を確認する。
2. CHILDES（Brown: Adam, Eve, Sarah; Suppes: Nina）で、平叙文の複雑主語率 ρ_D と極性疑問文の複雑主語率 ρ_Q を実測する（`08_EMPIRICAL_BRIDGE.md` §3 の手順）。
3. `11_SCORING_AND_DECISION.md` §6 の「ただ一つの命題」に着手する。

## commit 記録（ローカル）

| 時刻 (JST) | 内容 | SHA |
|---|---|---|
| 07:3x | 00_PROGRESS 初版、code/（3 本の検査と出力） | 36887a9 |
| 08:0x | 01–06（文献、既存研究、現象、形式モデル、命題 N、定理 C、命題 R） | f4d206f |
| 08:2x | 07–11、統合版 PROJECT2_POS_FULL.md | cb92205 |
| 08:3x | 本表の更新（最終） | 会話の報告に記載 |

いずれもローカル commit。**リモートには未 push。**
