# Stage 7 (Claude) — 証明の依存関係と削減余地

基準：PR #761 のTeX（main `fa4a07d6` と同一）。行数は証明環境の開始から `\end{proof}` までのTeX行数（目安）。

## 1. 主定理への依存

```
Thm completion (i)⇒(iii)
 ├─ d̄≥2 : M1 → M3 Uniform reduction(84) → M4 height(13) → M5 move(14)/savings(30)/equal(26)
 └─ d̄=1 : M1, M2(minimal 10, idem 16, restricted 29)
           → M11 One decomposition(59, E2)
           → M10 Local period(42) ← M9 Sites(38) ← M8 Exchange(53) ← M7 Return(15), M6 Crossing(29)
                                   ← 段落「A common bound」(≈42, 番号なし)
Thm completion (iv)⇒(i) : M13 hard family(source 23, boundary 13, encoded 24, delete 21)
Thm main : 上記 + M14 learning(sorted 37, ordinary 40, binary 31, reduced 59, texts 37)
付録C.1 Prop degree(77) ← Sites, Exchange, common bound, One decomposition
```

一穴の上界（M6–M12）は Theorem 1 の (a)–(d)、Theorem 2 の (iii)、付録C.1 の次数8 のすべてに効く。二穴（M3–M5）、下界（M13）、学習（M14）は各一系統にしか効かない。

## 2. 候補の比較

| 候補 | 削除できる独自命題 | 代わりに必要な数学 | 適用範囲 | 量的保証 | 判定 |
|---|---|---|---|---|---|
| A. Crossing を既存定理へ | Crossing（29行） | ORW Interchange／MVS 平衡矩形被覆＋等長化・印の整合 | M8, C.1 | 要再計算 | **不成立**：等長・固定位置の交換は片の途中を切るので「一片だけ添字を変える」形にならない（COUNTEREXAMPLES F3）。Crossing 自体が ORW 型の短い証明。置換しない |
| B. Return・Exchange・共通評価の一体化（P1） | Return（15）、Exchange（53）、共通評価段落（≈42） | Few sites（約60行、Return の論法を内包） | M10, C.1 | 同一 | **採用推奨**。三つの命題・一つの抽象インターフェース(a)(b)(c)を一つの具体的補題に。英語TeX完成・コンパイル確認済み |
| C. 低ランク段の Sites 撤去 | Sites の各段での再適用 | 型だけからの短い相対帰還 | M10 | — | **不成立**（Round 3 C7：型だけでは相対帰還が保証されない）。文法構造の新しい原理が必要 |
| D. 全段を群（T2）で処理 | Return・Exchange | 各段で基準冪の型が群に入ること | M10 | — | **不成立**（C8：低ランクでは e に戻らない、radix 系列で ℓ 依存は必要） |
| E. 対角C.1を一段のK到達（P3）で短縮 | Step 3–5（可換性・バッチ・冪等化） | P3（零和＋原始根＋非単元イデアル） | C.1 | 次数 8→9 | **不採用**：次数8を失う |
| F. 一穴の上界を単項CFLの周期性（Parikh／半線形）から | Local period | 単項CFGの閾値・周期の評価 | M10 | 指数型のみ | **不成立**：既知の評価は非終端記号数について指数的で、τ・代入可能性を使う多項式評価は文献に見当たらない（F5） |
| G. 二穴の一様簡約（84行）を既知の有界言語論へ | Uniform reduction | Ginsburg–Spanier 等 | M3, M5, M14 | — | 未着手に近い。無平方語があるので「長い語は冪を含む」型の既知定理では代替不可（F6）。型付き二切断移動は本稿固有 |

## 3. 優先順位の判断

1. 一穴の中核（Crossing・Distinct powers・Sites・Local period・One decomposition）は、既知の三つの障害——ℓ に依存する下界（radix 系列）、型だけでは相対帰還が出ない（C7）、単一交差では回文が反例になる（F1）——のそれぞれに一つずつ対応しており、どれも単独で削れない。
2. 削れるのは、それらを結ぶ**中間インターフェース**である。現行では Return → Exchange(a)(b)(c) → 共通評価段落 → Local period／C.1 と三段の受け渡しがあり、(a)(b)(c) は共通評価段落でしか検証されない。P1 はこれを一段にする。
3. 学習（M14）と二穴（M3–M5）は工学的で長いが、既存定理（Yoshinaka 2015 の多ソート枠組み）を既に使っており、本研究で追加削減できる独自数学は見つからなかった。

## 4. 査読負担への影響（見積り、実測ではない）

P1 により第5節の番号付き命題は 7→6（Return, Exchange 削除、Few sites 追加）、番号なしの主張（共通評価段落）が 1→0。第5節のTeX文字数は約8%減。査読者が検証する抽象仮定 (a)(b)(c) とその個別検証が消える。代償として、Exchange の「語だけに関わる」というモジュール上の説明（部品表の注記）は失われる。数値目標に換算しない。
