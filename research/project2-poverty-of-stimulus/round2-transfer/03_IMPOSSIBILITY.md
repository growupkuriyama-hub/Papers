# 03 不可能性・反例（6.3 の反例探索を先行）

依頼書 §6.3 の五種の反例を、すべて同じ世界族 𝔉 とその変種で固定して示す。

## 1. 補助構文を全部知っていても目標が異なる二世界 [PROVED IN THIS RUN]

**Proposition T2a (sharing is unverifiable on its rare part).** Let 𝔉_C be 𝔉 with every subject slot (the NP of S → NP Aux VP, and the NP of RC → who NP Aux Vt) restricted to Y₀, with the same rule probabilities elsewhere, the complex-subject probability being 0. Let ρ be the per-sentence probability, in 𝔉, that a sentence (declarative or question) contains a complex subject. For every learner f deciding whether complex subjects are allowed in questions, after m i.i.d. sentences,
  P_𝔉(f errs) + P_{𝔉_C}(f errs) ≥ (1 − ρ)^m.
Objects, two-sided positions and everything else that does not involve a complex subject have the same law in both worlds.
*Proof.* Round 1, Lemma TV, with the "complex" event = sentence contains a complex subject: conditioned on its absence the two laws coincide, and its probability is ρ in 𝔉 and 0 in 𝔉_C. Then (C2) of Round 1, Theorem C. ∎

**含意**：目的語・述語名詞・両側位置からの移送（命題 I、`05` Exp4 の「両側学習器」）が速いのは、**主語位置と目的語位置が同じ範疇を共有する**という仮定 B3 によるもので、データによるものではない。B3 を確かめるデータは「どこかの構文での複雑主語」だけである。

## 2. 共有範疇を学んでも別の構造操作を選べる二文法 [PROVED IN THIS RUN]

命題 L（`04` §4）：範疇 X が正しく決まっても、線形規則の世界 𝔉_L とは区別できない。B1（規則は範疇を参照する）は学習されない。

## 3. 同じ観測に一致する別の有限状態規則

**Proposition W (no local-window shortcut) [PROVED IN THIS RUN].** For w ≥ 1 and a set W of (w, w)-windows (w tokens left, w tokens right, padded with boundary symbols), let First_W(x) (resp. Last_W(x)) be the first (resp. last) Aux of x whose window lies in W. For no w and no W does First_W (or Last_W) select the main Aux on all of L(S).
*Proof.* Pick x₁ = A a B ∈ L(S) with A ∈ X, B ∈ L(VP), |A|, |B| ≥ w (e.g. A = the N (who a v_i)^w, B = v_t the N (who a v_i)^w); its main Aux is the displayed a, so its window ω must be in W.
First_W: x₂ = the N who a v_c that x₁ a v_i ∈ L(S) (subject = the N + RC → who Aux VP with VP → Vc that S). In x₂ the occurrence of a from x₁ is not the main Aux and precedes the main Aux (the last a). Its window is ω, since |A|, |B| ≥ w. So First_W(x₂) is not the main Aux.
Last_W: x₃ = the N a v_c that x₁ ∈ L(S). The a from x₁ follows the main Aux of x₃ and again has window ω (B is sentence-final in both). So Last_W(x₃) is not the main Aux. ∎

計算機確認（`06` Exp3）：長さ 16 までなら幅 3 の First 規則が存在するが、長さ 20 で幅 5、長さ 24 で幅 6 まで反例が現れる。first Aux, last Aux, 「who の直後でない最初の Aux」は長さ 24 までの 70,386 文でそれぞれ 49,444, 47,008, 38,476 文を誤る。

**範囲の限定**：命題 W は局所窓（strictly local な検査）＋順序選択の族に対するもの。正則先読みつきの合理的関数、二方向変換器（正則関数）が主節助動詞の前置を 𝔉 上で計算できるかは**未解決**。前置の判定は「接頭辞が L(NP) に属し接尾辞が L(VP) に属する」ことで、L(NP) は中央埋め込みにより正則でないが、それだけでは合理的関数の不可能性は従わない（約束問題）。[未解決補題 U1]

## 4. 負の転移

- 命題 P(iii)（`04`）：∃ 合成の学習器は、構文を加えるほど誤った併合が増える。
- 命題 C（`04`）：重さに敏感な構文（所有格 's）を ∀ 合成に加えると、複雑名詞句が範疇から落ち、複雑主語の疑問文を一切作らなくなる（制限 C 型）。

## 5. 証拠の組合せの最小性

定理 A (A3)(A4)：文末の位置を全部取り除くと（文頭の文脈だけ）補文の外装 e が残り、文頭を取り除くと（文末だけ）等位の外装 k_F が残る。どちらの補助位置も単独では不可欠でないが、少なくとも一方の端ずつ、または両側位置（命題 I）が必要。

## 6. 依頼書 §4 の四条件の比較（𝔉 での結論）

| 条件 | 結論 | 根拠 |
|---|---|---|
| 1. 目標構文のみ、直接例なし | 複雑主語へ一般化しない（閉包 = 単純名詞句のみ）。学習器非依存にも識別不能 | `06` Exp1「target-only」；命題 T2a・L |
| 2. 目標＋補助、共有あり（∀ 合成、二つの端） | 範疇が X に一致し、疑問文は Q*（全深さで H） | 定理 A |
| 3. 共有の仮定を外す | 独立化（𝔉_C）では誤り、∃ 合成では過剰生成、不完全な構文の混入では一般化消失 | 命題 T2a・P・C |
| 4. oracle（X を与える） | Q* | 定義 |
