# 02 モデルの比較と主モデル

## 1. 前回モデルの監査（必須修正への対応）

| 指摘 | 今回の対応 |
|---|---|
| G1 では主節助動詞が「who の直後でない最初の Aux」で決まり、有限状態で書ける | 新しい文法族 𝔉 では、関係節の中央埋め込み・補文・文の等位接続を任意の深さで許す。first・last・「who の直後でない最初」の三規則は 𝔉 でそれぞれ大量に誤る（`06` Exp3）。窓幅 w の局所規則は、どの w でも誤ることを証明した（命題 W）。一般の合理的関数・二方向変換器を排除できるかは**未解決**（主張を限定） |
| H 対 L と H 対 C を分ける | 今回扱うのは「疑問文規則が参照する範疇の中身」。H 対 L は規則形式バイアス B1 として残り（命題 L）、H 対 C は共有の検証不能性（命題 T2a）として残る。どちらも解決済みとしない |
| 命題 N は前回モデルの帰結にすぎない | そのとおり。今回のモデルでは、補助構文（平叙文の各位置）の観測が範疇の中身について情報を持つ。ただし「共有そのもの」については命題 T2a で再び同型の障壁が現れる |
| L 世界に不自然な平叙文を割り当てない | 今回の世界の違いは「範疇がどの文脈の閉包として決まるか」であり、平叙文の分布は**同一の文法 𝔉** から生成する。差は学習者の合成規則（∀ か ∃ か、どの文脈の形を使うか）から生じる |

## 2. 比較した三つのモデル

| モデル | 内容 | 採否 |
|---|---|---|
| M1 共有潜在文法＋部分観測 | 世界 = 文法 G と構文ごとの用法。目標 = 疑問文の主語範疇 | 外装組みとして採用。潜在木は使わず、文字列の文脈だけで閉包を定義する（ラベル置換に自動的に不変） |
| **M2 多構文の分布的閉包（主モデル）** | 構文（位置）ごとの文脈集合の Galois 閉包で範疇を決め、疑問文規則はその範疇を参照する | **採用**。Yoshinaka 2015 の概念束の外装組み（C† と S‡）にそのまま乗る |
| M3 一般バイアス＋多タスク | 共有表現を複数課題で学ぶ（Baxter 2000） | 比較対象のみ。診断領域が訓練分布の台の外にある点で、多タスクの平均誤差保証は直接使えない |

## 3. 主モデル M2 の定義（English）

**Grammar family 𝔉.**
```
U  → S | S and U
S  → NP Aux VP
NP → the N | NP RC
RC → who Aux VP | who NP Aux Vt
VP → Vi | Vt NP | Vc that S
```
with pairwise disjoint lexical classes N, Aux, Vi, Vt, Vc and the function words the, who, that, and. Variants: **POSS** adds `S → Poss N Aux VP`, `Poss → the N 's`; **LDX** adds `RC → who NP Aux Vc that NP Aux Vt`; **PUT** adds `VP → put NP in NP`. L := L(U), X := L(NP), Y₀ := {the N : N ∈ N}. Target construction: `Q → Aux NP VP`, Q* := L(Q) = Aux·X·L(VP).

**Contexts and closures** (Yoshinaka 2015, §3, notation C†). For C ⊆ Σ*×Σ*, C† := {u : l u r ∈ L for all (l,r) ∈ C}. Ctx(Y₀) := {(l,r) : l y r ∈ L for all y ∈ Y₀}. Shapes: INIT = {(ε,r) : r ≠ ε}, FIN = {(l,ε) : l ≠ ε}, INT = {(l,r) : l, r ≠ ε}.

**Category-referring rule (bias B1).** For Z ⊆ Σ*, Q[Z] := Aux·Z·L(VP).

**Pooling semantics.**
- ∀ (concept) semantics: category estimate = (Ctx(Y₀) ∩ C)† for a chosen family C.
- ∃ (substitution) semantics: u ∼ v iff they share a context in C; category = class of Y₀ under the transitive closure (Clark & Eyraud 2007 style).

**Learning targets.** (i) category identification: estimate = X; (ii) question task: Q[estimate] = Q*.

**用語の注意**：論文 09（*Context versus Kernel Presentations*、旧題 *Frames versus Exemplars*）では frame が文脈の意味で使われている。混同を避けるため、本ラウンドでは「文脈を保ったまま単純名詞句の前後に付く列」を**外装（wrapper）**と呼ぶ（補文の外装 e、等位の外装 k_I, k_F）。

## 4. 学習者が事前に持つもの・経験から得るもの

| 事前（バイアス） | 経験から（補助構文の観測） |
|---|---|
| B1：疑問文規則は分布範疇を参照する（Aux·Z·VP の形）。線形規則を仮説に入れない | 文脈集合 Ctx(Y₀)（単純名詞句の現れる文頭・文末・内部の文脈） |
| B2：範疇は文脈の**∀**合成（Galois 閉包）で決める | 閉包 C† の中身（複雑名詞句がどの文脈に入るか） |
| B3：疑問文の主語範疇は平叙文の名詞句範疇と同じ（共有） | 共有の検証は単純名詞句の範囲でだけ可能（命題 T2a） |
| 文脈の形（文頭・文末・内部）が観測可能であること | どの形の文脈が実際に現れるか |
