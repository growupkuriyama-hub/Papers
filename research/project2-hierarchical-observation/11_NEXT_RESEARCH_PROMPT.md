# 11 次回の研究依頼（そのまま使える形）

## 依頼

あなたは数理言語学・代数的言語理論・文法推論の共同研究者であり、著者に迎合しない査読者である。以下の研究を**再開**し、新しい数学を証明または反証してほしい。

### 保存

- リポジトリ `growupkuriyama-hub/Papers`、ブランチ `project2/hierarchical-observation-research`、フォルダ `research/project2-hierarchical-observation/`。既存の記録を消さず追記する。`main`・既存論文・他ブランチは変更しない。マージ・PR・投稿はしない。
- 最初に `00_PROGRESS.md` を読み、`main` の SHA と日時を記録して push する。以後、補題一つ・反例一つ・実験一つごとに追記して push し、push の成否と SHA を確認する。
- 新しいファイルは `12_` から番号を振る。

### 前回までに分かっていること（すべて再検証可能な主張として扱う）

- 04 N1：`D_1` に安全な合同はすべて統語合同（双巡回）に含まれる。N1.3：`D_1` を衝突ごと埋め込む言語では、安全な observer の像は必ず `B` を割り算として含む。N1.4：`B` は可換×有限を割らない。
- 04 N3：`D_k` は「極性つきの種類なしの高さ × 有限」で安全 ⇔ 全括弧の極性が正しい。05 P1：括弧の種類は不要。
- 05 P2・P3：if–then、混合言語 `L_m`（`x^n D_1 y^n`）は高さ × 有限の局所型で安全。E1：TCS #1 の再構成は型有限な文法を持つ対象について無限 observer でもそのまま通る（新規性は主張しない）。
- 05 P4：前回の反例 A5-R は Parikh × 形で安全（数える型）。
- 失敗ルート：Q1 第二種の分離例（04 F1）、「無限 observer の障害は双巡回だけ」という二分法（04 F2）。

### 最優先の課題

**課題 1（旗艦 F1 の (ii)⇒(i)）**：CFL `L` について、「`L` に安全な任意の observer の像が `B` を割り算として含む」なら「`D_1` が `L` に衝突ごと埋め込まれる」か。
- 先に回文言語を調べよ。予想 N4（統語合同が自明で、安全な合同は自明なものだけ）を証明または反証する。回文で (ii) が成り立ち (i) が成り立たなければ、F1 は反例を持つので、(ii) を「`B` が像の**準同型像**（割り算でなく）」に強めた形、または「可換×有限・周期的な observer では安全にならない」に弱めた形で修正し、修正形を検討する。
- 証明の戦略候補：CFL のポンピング対 `(u,v)` を `ψ(a)=u, ψ(b)=v` の候補とし、`⟨[u],[v]⟩ ⊆ Synt(L)` が可換か双巡回かで場合分け。半群論の Andersen の定理（冪等元を持つ単純半群が完全単純でない ⇔ 双巡回半群を含む）を道具の候補とする。

**課題 2（新規性の確認、課題 1 と並行）**：Alur–Kumar–Madhusudan–Viswanathan "Congruences for visibly pushdown languages"（ICALP 2005）、Meakin–Sapir "Congruences on free monoids and submonoids of polycyclic monoids"（J. Austral. Math. Soc. A 54, 1993）、Yoshinaka "General perspective on distributionally learnable classes"（MoL 2015）の本文を読み、04 N1・N3、05 E1 と同値または包含する主張がないかを定理番号つきで記録する。

**課題 3（F2：可視 RS の特徴付け）**：固定の極性 `ν` について `⋃_s RS_{h_ν×s} ∩ CFL` を特徴付ける。最初の目標：線形 CFL か一カウンタ言語に制限した版。

**課題 4（データの価格）**：`D_k`・if–then の特徴データの明示的な多項式を E1 (d) で計算し、極性を知らないことの価格（未知の `ν` の和クラス）を、前回の「不確実性の価格」と同じ tell-tale 下界の方法で調べる。

### 守ること

- ラベル `[KNOWN] [COROLLARY] [PROVED IN THIS RUN] [CONDITIONAL] [CONJECTURE] [COUNTEREXAMPLE] [EXPERIMENT ONLY] [FAILED ROUTE]` を使う。
- 有限の計算は証明ではない。見つけた反例は手で証明する。
- 正解の構文木・対象依存の解析器を observer に与えない。
- 「人間がこの方式で学ぶ」とは主張しない。
- 最後に D と E を同じ 100 点満点の基準で再採点し、GO / 条件付き GO / 方向転換 / NO-GO を判定する。
