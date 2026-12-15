# Stage 7 (Claude) — 原典照合

研究パック `Paper13_Stage6_Claude_Astra_Research_Pack.zip`（`SOURCE_MAP.ja.md` の合本頁）を使用。第三者文献のPDF・長い引用は転載しない。「照合済み」は本文を読んで仮定と結論を確認したもの、「目次のみ」は所在の確認だけ。

## 1. Ogden–Ross–Winklmann, An "Interchange Lemma" for context-free languages, SIAM J. Comput. 14(2), 1985, pp. 410–418（合本14-05, pp. 85–90）— 照合済み

- Definition 1（p. 411）：`Q_n(n_1,A,n_2)` は、長さ `n` の語のうち、`A` が左から `n_1` 文字目の次から始まり右に `n_2` 文字残す位置で現れる導出を持つもの。
- Lemma 1, 2（pp. 411–412）：長さ `n≥m≥r` について、`m≥|x|>m/r` の部分木がある。ある `(n_1,A,n_2)` に `|Q_n|/(|I|n²)` 以上が集まる。
- Interchange Lemma（p. 412）：`k≥|Q_n|/(c_L n²)` 個の語 `z_i=w_ix_iy_i` で、`|w_i|`, `|x_i|`, `|y_i|` がそれぞれ一定、`m≥|x|>m/2`、全 `i,j` で `w_ix_jy_i∈L_n`。
- 本稿との対応：Crossing は「長さ」の代わりに「各片の先頭文字の印」で位置を揃え、節点が片 `p` 全体と両隣の縁だけを覆うことを最低二印被覆節点で保証する。ORW は等長・固定位置が前提で、交換される `x` が片の途中を切りうる。
- 結論：Crossing を ORW の引用で置き換えるには「交換部分が一片ちょうどを含み他片の添字を固定する」橋渡しが必要で、その橋渡しは Crossing の証明と同じ長さになる。現行の「cf. ORW」という扱いが適切。

## 2. Mengel–Vinall-Smeeth, A lower bound on unambiguous context free grammars via communication complexity, arXiv:2412.03199v2（合本17-01, pp. 2–20）— §3 照合済み

- Definition 5：長さ `n` の語の言語が矩形とは、`n_1,n_2,n_3` と `L_1⊆Σ^{n_1+n_3}`, `L_2⊆Σ^{n_2}` で `{w_1}×L_2×{w_3}` の和集合になること。平衡は `n/3≤n_2≤2n/3`。
- Proposition 7：全語が長さ `n` の言語を受理するCFG `G` があれば、`n|G|` 個以下の平衡矩形の和に書ける（非曖昧なら非交和）。Lemma 10・Observation 11 は長さを注釈した文法 `G'` を経由する。
- 本稿との対応：Crossing の語 `u_0X_iX_jY_iY_jzv_0` は長さが添字で変わる。`(|X_i|,|Y_i|)` で鳩の巣を取れば等長化できる（`M` が `Λ_0²` 分の1になる）が、矩形の中間ブロック `[n_1,n_1+n_2)` の端は片の境界と一致しないので、矩形内の交換は「最初の三片のうち一片だけの添字を変えた語」を作らない。
- 結論：置換不成立（指示書の既知の注意と一致）。非曖昧性は本稿で使わない。

## 3. Pin, Mathematical Foundations of Automata Theory（合本07）— 該当箇所のみ照合済み

- Proposition 3.17（合本 text l.1443 付近）：半群の最小イデアルは高々一つ。有限半群では存在。
- Theorem 1.9（第V章）：有限半群で `J=D`。
- Proposition 4.37（§4.1 Structure of the minimal ideal）：有限半群は唯一の最小イデアルを持ち、それは単純で、構造図（Figure 4.2）を持つ。
- 本稿との対応：Lemma `lem:minimal`（最小像サイズの元＝`K`）と Lemma `lem:idem` は標準事実の特別な場合で、現行どおり `\cite{Pin2025}` を付けて短い証明を残すのが妥当（像の大きさの言葉で第5節に直結するため）。引用だけに置き換えても削減は数行で、第5節で使う「像の大きさ」という順序との接続を別に説明する必要が生じる。
- P3（a）で使った「単項生成半群の冪等元は一つ」「有限モノイドの非単元は両側イデアル」も標準事実（同書第II章・第V章の範囲。正確な番号は未照合）。

## 4. その他

| 文献 | 状況 | 本研究での位置づけ |
|---|---|---|
| Lothaire / BPR（可換な二語は共通の原始根の冪；Fine–Wilf） | 本稿既引用 `\cite{BPR}` の Prop. 1.3.1, 1.3.3 は今回再照合せず | P3(a) の Fine–Wilf の適用は標準 |
| Filmus, Lower bounds for context-free grammars（合本15-03） | 目次のみ | 平衡矩形による下界。F3 と同じ理由で Crossing の代替にならないと判断（本文未読のため断定しない） |
| Kimelfeld–Martens–Niewerth（合本17-02） | 目次のみ | 因子化表現。再帰文法の指定部分木へ移らないという Stage 6 の判断を変更する材料なし |
| 単項CFGの周期・閾値の記述量（Pighizzini–Shallit–Wang ほか） | 研究パックに無し・**原典未照合** | F5 の判断は自前の例（`C_t→C_{t-1}C_{t-1}`）に基づく |
| Esparza–Kiefer–Luttenberger（合本19-05）、Book–Otto（19-06）、再圧縮（16） | 目次のみ | 第5節の降下に対応する定理を見いだせなかった。詳細照合は未実施 |
