# 01 — Round 1 監査と訂正（2026-12-04）

読んだもの（Round 1 ブランチ上の原文）: `03_A_WORD_ORDER.md`（Lemma A.1〜Prop. A.5 の本文）、`code/e5_min_bx.py`、`code/e2_ccg_fibres.py`（rule_of / gen の定義）、`09`, `10`, `11`, `12`, `13`, `14`。Round 1 の統合版は Round 1 の bundle（verify 済み）から復元したブランチ上のものを使用。

## 1. 各結果の仮定・量化・依存関係

| 結果 | 量化・仮定 | 依存 | 監査結果 |
|---|---|---|---|
| Lemma A.1 (gap-sign) | ∀n, ∀d, ∀T。純一階 CCG の連鎖モデル（02 の記法）。 | なし | 正しい。証明は「k と k+1 を分ける節点はちょうど一つ」と「各部分木は位置ブロック」の二点で完結。 |
| Cor. A.2 | ∀n: fibre(d) = Sep_n ∩ IDes⁻¹(d)。単一語彙で一意なのは d 定数のときのみ | A.1, S&S Thm 2 | 前半は正しい。**後半（一般 n）は Round 1 で概略のみ → 下の §2 で完成**。 |
| Thm A.3 (1)–(3) | ∀n ≥ 1 | A.1 | 再読し正しいと判断。(2) ⊆ の「右端スラッシュ列の符号変化」論法、⊇ の σ1τ 分解とも欠落なし。 |
| Thm A.3 (4) | ∀n | S&S 2021 Thm 1–2 | [KNOWN]。 |
| Thm A.3 (5) | n ≤ 7 の計数のみ | — | [EXPERIMENT ONLY] のまま。 |
| Cor. A.4 | (a)⇔(d) ∀n; (b)⇔(d) は Knuth + 補順列; (c) は n=4 のみ | A.3, Knuth | 正しい。(b) の向きの規約を下 §3 で明示し、Round 2 で独立に計算確認（05）。 |
| Prop. A.5 | ∀k, n | なし | 正しい（初等的、既知の可能性大 — 新規性を主張しない）。 |
| E5 の分布 | n ≤ 7 | e2 の gen と同じ枠組み | Round 2 で**独立実装 3 種**（区間 DP・分解木公式・全括弧付け総当たり）で再計算し、n ≤ 8 の全順列・n ≤ 10 の分離順列で完全一致（09）。 |

## 2. Cor. A.2 後半の完成 [PROVED IN THIS RUN]
*Claim.* For n ≥ 1 and d ∈ {/,\}^{n−1}, the fibre Sep_n ∩ IDes⁻¹(d) is a singleton iff d is constant; the singletons are 12…n (d ≡ '/') and n…21 (d ≡ '\').
*Proof.* If d ≡ '/', Lemma A.1 gives pos(1)<pos(2)<…<pos(n), so π = 12…n; symmetric for '\'. If d is not constant (so n ≥ 3), pick k with d_k ≠ d_{k+1}. Let T₁ (resp. T₂) be the bracketing [1 [2 … [k−1 [ [k [k+1 k+2]] [k+3..n] ] ] …]] (resp. with [[k k+1] k+2] in place of [k [k+1 k+2]]), where [k+3..n] is right-branching and omitted if k+2 = n. Both are bracketings of [1,n] using only application and composition; with all six rules allowed, both are derivations. In T₁ the node splitting gap k has k on one side and {k+1,k+2} on the other, so k precedes k+2 iff d_k='/'. In T₂ the node splitting gap k+1 has {k,k+1} versus {k+2}, so k precedes k+2 iff d_{k+1}='/'. Since d_k ≠ d_{k+1}, the two orders differ, so the fibre has ≥ 2 elements. ∎

## 3. 包含が真になる最小の n（等号と真包含の範囲）
- n ≤ 2: Av(213,312) = Av(213) = Av(312) = Sep = S_n（全て等しい）。
- n = 3: Av(213,312) (4) ⊊ Av(213) (5) ⊊ Sep_3 = S_3 (6)。Av(213) ≠ Av(312)。
- n ≥ 4: さらに Sep_n ⊊ S_n（2413, 3142）。
- Round 1 の 11 §7.1-4 の「各包含は n ≥ 3 で真」は Mirror ⊂ Av(213) ⊂ Sep の鎖について正しい。Sep ⊂ S_n は n ≥ 4 から。訂正不要だが、上の表で明示した。
- 規約: 本研究の Stack 整列は**出力を n, n−1, …, 1（下位→上位）**にするもの。Knuth の通常の昇順整列は Av(231)。補順列 x ↦ n+1−x で Av(231) ↔ Av(213)。入力列は語順 π（左→右）そのまま。

## 4. Round 1 の誤り・弱点（訂正文書）
1. **Φ_grade（Round 1 の 11 §7.1-4）は偽**。最小 <B× 数 ≠ 「一要素ずつの非 LIFO 取り出し最小回数」。最小反例 π = 2314（05 で再現: c = 1, p_{M1} = 2）。[COUNTEREXAMPLE] として撤回する。
2. Round 1 の E5 は e2 と同じ枠組みでの計算だった（独立実装ではない）。Round 2 で独立に再現済み（数値は一致）。
3. Round 1 13 の「Proposition N1」は範疇モデルが未定義のままだった（「Steedman のオランダ語分析の範疇で」とのみ記述）。Round 2 の 06 でモデルを先に固定する。
4. Round 1 の 03 §3 の表の数値（Dryer）は Round 2 で再集計する（07, 10）。
5. 評価 43/74/60 は Round 2 の 13 で再計算する。
