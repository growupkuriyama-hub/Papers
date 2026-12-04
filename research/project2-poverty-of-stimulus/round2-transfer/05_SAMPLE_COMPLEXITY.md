# 05 T2・T3：データ量と必要なバイアス

## 1. T2 の結論

- **直接例がゼロの場合**：目標構文のみでは識別不能（命題 L、T2a）。B1–B3 のもとで補助位置を加えると、2 個の文脈（単純名詞句が文頭と文末に現れる文、極めて頻繁）とメンバーシップ質問で X が同定される（定理 A (A2)、Yoshinaka 2015 Thm 4 の設定）。これは「識別不能 対 定数個のデータ」という分離だが、MQ の中身（複雑な平叙文の文法性判断）が学習者に与えられている前提に依存する。
- **正例のみ・健全な学習器**：∀ 合成を観測だけで行う学習器は、複雑名詞句を**文頭（主語）と文末の両方で観測**するまで複雑主語へ一般化しない。待ち時間は約 1/ρ_init（平叙文で主語が複雑な率）。直接例（複雑主語の疑問文）の待ち時間 1/ρ_dir との比は定数（平叙文と疑問文の比）で、**指数的分離は得られない**。
- **両側位置**（put NP in NP の目的語）を使う学習器は 1/ρ_two で済み、主語の稀さを回避する。ただしその速さは共有バイアス B3 によるもので、命題 T2a により世界 𝔉_C では誤る。

## 2. 命題 [PROVED IN THIS RUN（学習器の定義からの直接の帰結）]

**Proposition T2b (attestation learner).** Let A_m accept u iff, in the first m sentences, u has been observed in some INIT context and in some FIN context that are also observed contexts of every y ∈ Y₀ (canonical case: (ε, a v_i) and (the N a v_t, ε)). Then (i) A_m never accepts a non-NP (by Theorem A (A2) in the canonical case; in general, conditional on Conjecture A2′); (ii) A_m accepts a complex NP only after some complex NP has appeared sentence-initially as a subject. Hence its waiting time for any complex-subject generalization equals the first occurrence time of a complex subject in a declarative, whose mean is 1/ρ_init under i.i.d. sampling.

**Proposition T2c (lower bound for any learner).** By Proposition T2a, any learner whose error in 𝔉 at time m is at most δ has error at least (1 − ρ)^m − δ in 𝔉_C, where ρ = rate of sentences with a complex subject (declarative or question). No auxiliary evidence that is free of complex subjects changes this.

## 3. シミュレーション（`06` Exp4、2,000 回平均、q_share = 0.3）

| ps（主語が複雑） | po（目的語が複雑） | put の割合 | 端の学習器 | 両側の学習器 | 直接例 |
|---|---|---|---:|---:|---:|
| 0.01 | 0.2 | 0.1 | 145 | 73 | 331 |
| 0.01 | 0.05 | 0.02 | 162 | 1,443 | 334 |
| 0.003 | 0.2 | 0.1 | 473 | 72 | 1,080 |
| 0.003 | 0.05 | 0.02 | 494 | 1,423 | 1,083 |

（単位：文の数。解析値 1/ρ と一致。）端の学習器と直接例の比はおよそ (1 − q)/q の定数。両側の学習器は目的語の複雑さと put の頻度に依存し、主語の稀さに依存しない。

## 4. T2 の指数分離 [FAILED ROUTE]

共有 B3 のある世界族では、すべての証拠が「文あたりの率」を持ち、深さへの一般化は CFG の代入（閉包）で無料になる。目標のみの学習器でも、複雑主語の疑問文を 1 例見れば同じ閉包で全深さに一般化できる。したがって分離は「率の比」（多項式・定数）であり、指数的にはならない。指数分離を作るには「深さごとに異なる疑問文の制限」を許す世界（共有のない世界）が必要だが、そこでは補助構文も役に立たない（命題 T2a と同じ理由）。依頼書の「確率の設計で結論を埋め込まない」条件のもとでは、自然な指数分離は見つからなかった。

## 5. T3：どの共有機構が必要か

| 機構 | 必要性 | 根拠 |
|---|---|---|
| B1 規則形式（範疇参照） | 必要（データでは選べない） | 命題 L |
| B2 ∀ 合成（概念閉包） | 必要。∃ 合成（代入可能性）では構文を足すほど悪化 | 命題 P |
| B3 構文（位置）間の範疇共有 | 必要。複雑主語が現れるまで検証不能 | 命題 T2a |
| 端の両側（または両側位置）の文脈 | 必要十分（𝔉 で） | 定理 A、命題 I |
| 補助構文の完全性（複雑名詞句を排除しない） | 必要。不完全な構文の混入で一般化が消える | 命題 C |

**誤った共有で負の転移が起きる範囲**：(a) ∃ 合成全般、(b) ∀ 合成でも、単純名詞句だけを許す構文（所有格など重さに敏感な構文）を合成に含めた場合、(c) 長距離抽出のある言語で関係節主語の位置を「安全」とみなした場合（命題 X）。

**構文固有の例外**：命題 C の所有格は「構文固有の例外」の典型。学習者がそれを例外と判定するには、その構文で複雑名詞句が**現れない**ことを証拠として使う必要があり、これは前回の定理 E（不在の罰則）の問題に戻る。

**記述量と経験の交換法則**：今回は得られなかった。得られたのは「文脈の形」の必要十分条件で、量的な交換は率の比（§3）にとどまる。
