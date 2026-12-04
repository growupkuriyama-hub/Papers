# 08 反モデルと不可能性

| # | 主張 | ラベル | 場所 |
|---|---|---|---|
| 1 | H と L はクラス水準で同じ Parikh ベクトルをもち、加法的重みの和と接頭辞和の任意の上下界では充填部を区別できない | [PROVED IN THIS RUN] | `04` 命題 I0.3 |
| 2 | 𝔄⁺ の不変量空間には、和が 1 の保存則が少なくとも三つ（節・名詞句・述語の数え上げ）あり、境界の予測が異なる。不変量空間だけからは境界は決まらない | [PROVED IN THIS RUN] | `05` 命題 1.2, 1.3 |
| 3 | L1 最小（語ごとの重み）は語彙の大きさに依存し、Agr 語が多いと誤った保存則を選ぶ | [PROVED IN THIS RUN] | `05` 定理 1.4 |
| 4 | 文末記号の重みを 0 にする制約がないと、自明な保存則（文末記号の数）が常に最小になる | [PROVED]（L1 = 2 で最小） | `05` §2 |
| 5 | 分布的な選択 S5 の同点の勝者には、疑問文を一つも生成しない重みが含まれる | [EXPERIMENT ONLY] | `05` §3、`11` |
| 6 | 文全体の 2-局所モデル（共有なし）は、主語が主語関係節で終わる H の疑問文を生成しない：接合部の bigram (Pred, 述語の頭) は D_Q の中でしか起こらない | [PROVED IN THIS RUN] | 下の命題 6.1 |
| 7 | 述語クラスは、k ≤ 3 の局所 ∩ 一つのカウンタでも、二つの独立した型付きカウンタでも表せない | [COUNTEREXAMPLE]（手で確認） | `06` §4 |
| 8 | 境界がわかっても主要部は決まらない（複合語・量化・等位） | [COUNTEREXAMPLE] | `07` §2 |
| 9 | 同じ深さの補文と関係節はカウンタで区別できない | [PROVED IN THIS RUN] | `07` §3 |
| 10 | 平叙文の非診断データは NEAREST と HEAD を区別しない | [PROVED IN THIS RUN] | `01` 命題 2.1 |
| 11 | Round 4 U2 の反例（観測済みセル数） | [COUNTEREXAMPLE] | `01` §1 |
| 12 | D_Q を除いた二世界 w_H と w_L は訓練分布が同一で、どんな学習者も両方で正しくなれない | [KNOWN]（二点法） | Round 1 |

## 命題 6.1（English）

In 𝔄 (VP = Pred), let x be a DECL whose subject u ends with a subject relative "that a p". Its H question a′ u p′ ? contains the bigram (p, p′) with p, p′ ∈ Pred. No sentence of L(𝔄) \ D_Q contains two adjacent Pred tokens. Hence no k-local language (k ≥ 2) learned from non-diagnostic sentences contains the H question; such a learner predicts C for these questions.
*Proof.* In 𝔄 a Pred token is preceded by an Agr. It is followed by ".", by "?", or, inside an NP, by P, that, or saw. A Pred followed by a Pred arises only when an NP ending in a subject relative is followed by a VP, i.e. only in questions whose subject ends with a subject relative; all of these are in D_Q. ∎
In 𝔄⁺ the same holds with p′ replaced by the first word of the VP. The experiment's C0 accepted 41–43% of the H questions, namely those whose subject relative is not subject-final (`11`).

## 観測同値性と、何がそれを壊すか

| 二世界 | 同一なもの | 壊す情報 |
|---|---|---|
| w_H と w_L（D_Q を除く） | 文字列の分布全体 | D_Q の例、または偏り（共有テンプレート ＋ 2-局所の名詞句クラス） |
| w_HEAD と w_NEAREST（D_A を除く） | 文字列の分布全体 | 平叙文の直接証拠（実データにある） |
| 補文と関係節の抽出（島） | カウンタの値 | that の左隣（2-局所）、ただし学習には不在の情報量が必要 |
| w* と v_I（境界） | 不変量の満たし方（どちらも全文で和 1） | 偏り（`05`）。今回の候補の中に、語彙の大きさに依存しないものはなかった |

## Gold 型の障壁

任意の CFL・計算可能な言語の正例からの同定は主張しない [KNOWN]。定理 X・Q は、固定した文法族 𝔄⁺ と正しい w* のもとでの結果である。
