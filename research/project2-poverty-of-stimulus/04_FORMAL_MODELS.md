# 04 形式モデルの比較と採用モデル

## 1. 比較したモデル

| モデル | 内容 | 採否と理由 |
|---|---|---|
| M1 潜在構造＋変換 | 文法 G の導出木に変換 τ を施す。木は潜在 | **一部採用**。変換を導出上の写像として定義し、構造ラベルは学習者に与えない。ただし潜在木の同定（Clark 2013 型）は今回の定理の前提にしない |
| M2 分布的証拠の移送（代入可能性） | 平叙文での文脈共有を疑問文へ移す | **バイアスの一例として採用**（命題 R(d)）。旗艦にしない：Clark & Eyraud 2007 で既知、しかも「一つの共有文脈で合同」という強いバイアスそのもの |
| M3 一般バイアス（MDL・ベイズ） | 記述長／事前分布＋尤度 | **採用**（定理 E）。事前分布が答えを埋め込む危険（§5.3(3)）は、定理 C で「学習器非依存の部分」と「事前分布に依存する部分」を分けることで扱う |
| M4（提案）構文共有範疇＋用法パラメータ | 範疇の**台**（どの下位型が可能か）と構文ごとの**用法**（その下位型の頻度）を分け、用法の結合強度を (A, B) で表す | **主モデル**。H/L/C の三つ巴と、結合強度による不在罰則の形の違いを一つの式で扱える |

## 2. 主モデル M★ の定義（English version follows）

### 2.1 玩具族 𝔉（構文の骨格）

終端記号 Σ = D ∪ N ∪ AUX ∪ V ∪ P ∪ {who}。文法 G1：

```
S  → NP Aux VP
NP → D N | D N RC
RC → who Aux VP
VP → V | V P NP
```

平叙文の導出の集合 T（埋め込みの深さは無制限）を、**主語**が `NP → D N` のもの T_s（単純）と `NP → D N RC` のもの T_c（複雑）に分ける。

変換：
- τ_H(t) = a · NP(t) · VP(t)（a は S 直下の Aux）
- τ_L(t) = 文字列 yield(t) の最初の Aux を先頭へ移したもの

**事実 F1**（G1 は曖昧でない）[PROVED IN THIS RUN]：G1 の文では、主語の中と VP の中の Aux はすべて who の直後にあり、S 直下の Aux は who の直後にない（直前は N か V）。よって S 直下の Aux は「who の直後でない最初の Aux」として一意に決まる。NP と VP は右再帰で、各 who Aux VP の VP は次の「who の直後でない Aux」の直前または文末まで伸びるので、部分木も一意。深さ 2 まで全 1,144 文で機械的にも確認（`code/toy_grammars.py` (a)）。

**事実 F2**（分離条件）[PROVED IN THIS RUN]：(i) τ_H, τ_L は単射。(ii) t ∈ T_s なら τ_H(t) = τ_L(t)。(iii) τ_H(T_c), τ_L(T_c), τ_H(T_s) は互いに素。
証明：τ_H(T_s) の文は「Aux D N V…」で 4 語目が V、τ_H(T_c) は「Aux D N who Aux …」で 4 語目が who・5 語目が Aux、τ_L(T_c) は「Aux D N who V …」で 4 語目が who・5 語目が V（who の直後に Aux が無い）。この形で三つは互いに素。単射性：先頭の Aux を取り除き、τ_H なら「主語の直後」、τ_L なら「主語内の who の直後」に戻す位置が F1 と同じ議論で一意に決まる。(ii) は単純主語では最初の Aux が S 直下の Aux であることから。深さ 2 まで機械確認（同 (b)(c)）。∎

**注（H は有限状態でも書ける）**：F1 より、本族では τ_H =「who の直後でない最初の Aux を前置」。つまり H と L の違いは有限状態か否かではない（`09` FR4）。

### 2.2 確率的な世界

用法分布：θ ∈ [0,1] と、T_s, T_c 上の固定した確率分布 ν_s, ν_c（語彙などの撹乱成分）に対し
  π_θ(t) = (1−θ)·ν_s(t)（t ∈ T_s）、 θ·ν_c(t)（t ∈ T_c）。

世界 w = (Ψ, θ_D, θ_Q)、Ψ ∈ {τ_H, τ_L, C}：
- 平叙文 X_1, …, X_{m_D}：yield(t)、t ~ π_{θ_D}、独立。
- 疑問文 Y_1, …, Y_{m_Q}：Ψ(t)、t ~ π_{θ_Q}、独立。Ψ = C のときは θ_Q = 0 とし、出力は τ_H(t) = τ_L(t)（t ∈ T_s）。
- m_D, m_Q は固定（情報を持たない）。

F1・F2 より、各観測文字列から導出 t（したがって主語の型と、疑問文なら H 形か L 形か）が一意に読み取れる。データは十分統計量 (k_D, k_Q^H, k_Q^L) と撹乱成分に分解される。k_Q = k_Q^H + k_Q^L。

### 2.3 学習器

学習器は、データ Z から診断領域での振る舞い f(Z) ∈ {H, L, C}（複雑主語の疑問文をどの形で作るか、作らないか）を返す任意の（確率的でもよい）写像。

ベイズ学習器（定理 E）：仮説 H, L, C に事前重み π_H, π_L, π_C。撹乱成分 ν には三仮説で共通の事前分布を置く。用法パラメータの事前分布は三種：
- (U) 非結合：θ_D ~ Beta(α_D, β_D), θ_Q ~ Beta(α, β) が独立。
- (T) 結合：θ_Q = θ_D ~ Beta(α, β)。
- (K) 中心化階層：θ_Q | θ_D ~ Beta(κθ_D, κ(1−θ_D))。κ が結合の強さ（κ → ∞ で T、κ が小さいと U に近い）。

いずれも、平叙文を見た後の θ_Q の予測分布が Beta(A, B) になる（(K) は θ_D を推定値 ρ̂_D で置き換えた近似のとき）：
- (U)：(A, B) = (α, β)
- (T)：(A, B) = (α + k_D, β + m_D − k_D)
- (K)：(A, B) = (κρ̂_D, κ(1 − ρ̂_D))  `[CONDITIONAL]`（プラグイン近似）

A は「未観測の下位型（複雑主語）の事前＋間接の擬似出現数」、B は「単純主語の擬似出現数」。

## 3. English version of the core definitions

**Family 𝔉.** G1: S → NP Aux VP; NP → D N | D N RC; RC → who Aux VP; VP → V | V P NP. T = T_s ⊔ T_c by the subject expansion. τ_H(t) = a·NP(t)·VP(t) with a the S-level Aux; τ_L(t) fronts the leftmost Aux of yield(t).

**Fact F1/F2.** G1 is unambiguous; τ_H, τ_L are injective; τ_H = τ_L on T_s; τ_H(T_c), τ_L(T_c), τ_H(T_s) are pairwise disjoint.

**Worlds.** w = (Ψ, θ_D, θ_Q) with Ψ ∈ {τ_H, τ_L, C}. Declaratives are yields of i.i.d. draws from π_{θ_D}; questions are Ψ-images of i.i.d. draws from π_{θ_Q}, where π_θ = (1−θ)ν_s + θν_c; world C has θ_Q = 0.

**Learner.** Any measurable (possibly randomized) map f from data (X_{1..m_D}, Y_{1..m_Q}) to {H, L, C}. The (A,B)-Bayes learner has posterior predictive θ_Q ~ Beta(A, B) under H and L, and θ_Q ≡ 0 under C.
