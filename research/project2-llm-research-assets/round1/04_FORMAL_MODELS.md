# 04 — Formal models（選抜 2 方向 A・C）

## A. Data geometry: path coverage vs laminar reach

### A.1 対象
- 目標族 X_{k,r} = { w_x = a_{1,x_1}…a_{r,x_r} b_{1,x_1}…b_{r,x_r} : x ∈ [k]^r }（06 L1249–1262、位置別字母、交差骨格）。rank-4 二値（k=2, r=4）を主に扱う。
- 物理順序 π ∈ S_4：抽象座標 π(j) を物理スロット j に置く（`ofet_audit_v32.permute_vec`）。訓練集合 K^π。
- **座標の表記**：原稿の文字列表記 x_0x_1x_2x_3 は、スクリプトの bit (3,2,1,0) に対応（`results/a4_witness_paths.txt` で reach 集合から逆算して確認）。

### A.2 三つの「到達」演算子（すべて K ⊆ X_{k,r} → 部分集合 of [k]^r）
1. **LReach(K)**：06 の固定 fan-out-2 learner の正確な到達集合（`thm:laminar-trace-exact`、ancillary の `laminar_reach`）。
2. **Cover_k(K)**：Chang Def 3.1–3.2 の正例への移送。入力は長さ 2r の語、Consistency は正例のみなので空虚（f ≡ 1）。index set I は 2r 位置の任意部分集合。
3. **Cover^{(f)}_k(K)**：I を物理位置の ≤ f 個の極大区間の和に制限したもの（新定義、局所性の効果を分離するため）。
4. 対照：**Bi(K^π)**（BOS/EOS 付き 10 トークン語の bigram support、cyclic な隣接対＋端点）、Tri、位置 unigram。

### A.3 観測プロトコル
- **(POS)** 学習者は K^π の語のみを受け取る（各 5 語、反復提示）。損失は次トークン交差エントロピー。評価：全 16 有効語と 240 個の slot 不整合語の対数尤度（全列挙で正規化不要、語彙 18、長さ 10 固定）。**真の評価分布**は「X_{2,4} 上の一様分布」ではなく、*未観測有効語の順位付け*を inductive bias の指標とする。MLE 最適解は未観測語に 0 を与える（05 Prop P0）ので、汎化は目的関数の帰結ではない。
- **(FUNC-overlap)** 【定義のみ、本ラウンド未実施】入力 x ∈ [n]^ℓ、出力 f(x)。test 項目を (i) 単一代入で訓練 anchor から到達、(ii) 互いに素な並列代入で到達、(iii) **重なる index set の逐次連鎖でのみ到達**（Chang 被覆内・laminar 被覆外）、(iv) 被覆外、に層別し、(iii) の正答率が (i) 側か (iv) 側かで Chang path 被覆と laminar 被覆を識別する。POS とは観測（出力ラベルあり）が違うので別プロトコル。

### A.4 資源
- unique 訓練例 5、反復で総 update 数を固定（300 full-batch steps）。パラメータ数：TF 103,058、TF-window2 103,058、GRU 27,282（実測）。
- **禁止された同一視**：fan-out ≠ head 数、rank ≠ layer 数、trace ≠ attention 窓。window-2 attention は「局所性を強めた比較モデル」として使うだけで、fan-out 2 の実装ではない。

### A.5 旗艦候補命題（量化明示）
**(T-A′)** 任意の K ⊆ X_{k,r} について LReach(K) ⊆ Cover_1(K)（証明 05 Thm A.1）。差 Cover_1 ∖ LReach の各元は「重なり合う index set の逐次代入連鎖」を必要とする、という特徴付け（**未証明、05 Conj A.6**）。
**(H_A、ニューラル移送仮説)** 標準 Transformer に対し、未観測有効語の対数尤度は、cyclic bigram 対数尤度を統制した後も 06 到達性で上がる（05/06 で定義する item-level 回帰係数 β_reach > 0）。

## C. Algebraic abstractions: quotient vs relational（形式化のみ）

### C.1 課題の区別
- **(REC)** 語 w の全 suffix について L 所属を正しく返す状態 → 最小は Myhill–Nerode（右合同）、モノイド版は構文モノイド。
- **(SUB)** 共通の正文脈を持つ 2 断片の置換が L を出ない、を保証する抽象 h:Σ*→Q（03 の safety）。cmp_f(L) は Q の最小サイズ、qcmp_f は構文モノイドの商に限った最小。
- 群 G、部分群 H、L_H = {w : 積(w) ∈ H} について：最小 DFA の状態 = 右剰余類 H∖G（|G:H| 個）、構文モノイド = G/core_G(H)。**右剰余類分割が両側合同（モノイド商）になる ⇔ H 正規**（標準事実）。

### C.2 旗艦候補命題（未証明）
**(T-C′)** 並列プレフィックス（結合的集約）でしか状態を計算できない計算モデルが REC/SUB 課題で実現できる有限抽象は、構文モノイドの**商**（qcmp 側）に限られ、逐次更新モデル（RNN）は右合同・relational 抽象（cmp 側）も実現できる。Zhang & Li（2609.29951）の「Transformer で回復された剰余類分割は全て正規」の観察を、この区別の特殊例として説明する。
- 難所：Transformer は文字通りの結合的スキャンではない。「固定精度 Transformer = C-RASP」（Yang et al. 経由）など、計算モデルを固定したうえでの定理が必要。
- 最も危険な反例：(i) 一様 i.i.d. 入力で順序を見ない最良解が abelianization に収束する（Zhang & Li の別の結果）ため、正規性は**統計的理由**（順序非依存予測の最適性）でも説明できる；(ii) 03 の K_n 族は単項・可換で、商/関係のギャップが走行積課題に現れない（03 `group:thm:commutative-collapse` はアリティ方向の崩壊であり商/関係ギャップは残るが、学習課題としては周期 3 の計数器と打ち切り計数器の比較になる）。

### C.3 設計した実験（未実施 `[NOT EXECUTED]`）
S_3、H = 位数 2 の非正規部分群、課題 =「積の右剰余類 H·g を出力」。Transformer と GRU を同パラメータで訓練、隠れ状態を層ごとに量子化して (a) 右剰余類分割（3 クラス）、(b) 正規部分群 A_3 の剰余類（2 クラス）、(c) 完全状態（6）のどれに近いかを因果パッチで判定。予測（T-C′）：Transformer は (a) を内部状態として実現せず、(c) または出力層だけで (a) を作る；GRU は (a) を状態として実現。
