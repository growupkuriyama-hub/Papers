# 02 — 定義・測定法の確定（Round 1, 2026-12-05）

本ファイルの定義は `main.tex` 改訂版 §2 と一致させる。

## 2.1 木・文脈・サイズ
- Σ：有限 ranked alphabet。Σ_k は arity k の記号。r = 最大 arity（文法の規則で使われるもの）。
- T_Σ：ground terms。|t| = 展開木のノード数（DAG 圧縮長・高さ・記述長とは区別）。
- 1-hole context：□ をちょうど一回含む項。恒等文脈 □ を許す。|c| = □ 以外のノード数。c[t] は代入。|c[t]| = |c| + |t|。
- 固定符号化（前置記法で記号を1トークン）ではトークン長 = ノード数。括弧付き符号化でも高々定数倍（≤ 3|t|）。

## 2.2 有限 Σ 代数と observer
- 𝒜：有限 Σ 代数（carrier A、各 f∈Σ_k に f^𝒜: A^k → A）。h: T_Σ → 𝒜 は一意な準同型。q = |A|（carrier の大きさ）。h(T_Σ) は部分代数で、到達可能な型の集合。定理中の q は carrier 全体の大きさ（上界として安全）。
- 文脈 c は h に関して単項多項式写像 p ↦ h_c(p) を誘導し、h(c[t]) = h_c(h(t))。（帰納法：c=□ は恒等、c = f(t₁,…,c',…,t_k) なら h_c(p) = f^𝒜(h(t₁),…,h_{c'}(p),…).）したがって h(t)=h(u) ⇒ h(c[t]) = h(c[u])。

## 2.3 正規木文法（RTG）
- G = (N, Σ, P, S₀)、規則は A → f(A₁,…,A_k)（k=0 を含む）、開始記号は一つ、unit rule なし。各子は独立に導出（同一部分木の強制コピーではない）。
- L_G(A)：A から導出される木の集合。L(G) = L_G(S₀)。
- productive：L_G(A) ≠ ∅。reduced：全非終端が productive かつ S₀ から到達可能。
- m = |N|、P = |規則|、||G|| = Σ_ρ (1 + arity(ρ))（記号名を定数トークンと数える）。名前のビット長を含めても O(||G|| log ||G||)。
- θ(G) = max_A min{|t| : t ∈ L_G(A)}（全非終端 productive のとき）。
- 型付き対 (A,p) が realized ⇔ ∃ t ∈ L_G(A), h(t) = p。
- τ(G,h) = max_{(A,p) realized} min{|t| : t ∈ L_G(A), h(t) = p}。τ ≥ θ。

## 2.4 型付き代入可能性
- D_L(t) = {c : c[t] ∈ L}。
- L は h-substitutable（クラス 𝒞_h、正規なものは 𝒞_h^reg）⇔ ∀ t,u ∈ T_Σ：h(t)=h(u) かつ D_L(t)∩D_L(u) ≠ ∅ ⇒ D_L(t) = D_L(u)。
  - 全 ground terms に量化（導出内部の非終端に限らない）。D_L(t)=∅ の t は条件に自明に寄与しない。したがって「L の木の部分木」だけに量化しても同値（D_L(t) ≠ ∅ ⇔ t がある L の木の部分木）。
  - 強い認識合同（常に D 一致）とは異なる：共起があるときだけ一致を要求。
- 合同性（Lemma N）：D_L(s_j) = D_L(t_j)（全 j）⇒ D_L(f(s⃗)) = D_L(f(t⃗))。h の一致は不要。

## 2.5 学習モデル
- 正例のみ。set-driven operator B：有限 S ⊆ T_Σ ↦ RTG B(S)（S の集合のみに依存）。順序・重複・所属質問・負例・構文 oracle・真の非終端は与えない。h（固定 observer）は既知。
- 特徴標本（02-v4 Def. と同じ）：有限 K ⊆ L が B と L の characteristic sample ⇔ ∀ 有限 S（K ⊆ S ⊆ L）で L(B(S)) = L。
- 総サイズ ||K|| = Σ_{t∈K} |t|（展開ノード数）。個数 #K とは別。
- 更新時間：入力 S の総サイズ n_S = Σ_{t∈S}|t| に対する時間。
- Gold 型：text・learner・TxtEx・locking sequence（Blum–Blum）は 02-v4 と同じ。下界は locking sequence 版も与える。

## 2.6 正規化について
- 依頼書の通り「1開始記号・unit rule なし」で進める。unit rule を含む文法は ε 除去と同様に除去でき、非終端数は不変、規則数は高々 m 倍になるが、本ラウンドでは扱わない（本文で仮定として明記）。
- 上界定理は「G が全非終端 productive」で述べる（θ が有限になるため）。到達可能性は Part B の trim で処理。
