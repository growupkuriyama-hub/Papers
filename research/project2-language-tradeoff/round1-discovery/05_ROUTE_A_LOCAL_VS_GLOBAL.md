# 05 — ルート A: 局所的・構成的な符号化と大域的情報量の分離

## 0. 結論の要約
局所性クラスによって答えが三通りに分かれる。
1. **有限状態（MSO）の局所性では、在庫の大きさに分離はない**（Thm A1）。大域的な最適 sup χ が有限なら、有限状態の標示がちょうどそれを達成する。
2. **厳密に局所的な格（SL_w）**は、一様な再帰の上で節をまたぐ混同を一切解消できない（Thm A2）。
3. **混同が無制限に広がる**とき、大域的には長さ Θ(log d) で足りるが、逐次的な有限状態標示は Ω(d) を要し、格の積み重ね（HOM）は d + O(1) でそれを達成する（Thm A3）。

いずれの証明も初等的（一様化、経路の局所型、単項入力のポンピング）。**局所／大域の分離からは深い新法則は出ない**、というのがルート A の主結果（否定的）。

## 1. Theorem A1（有限状態局所性は在庫を増やさない）[PROVED; 既知の道具の系、UNVERIFIED NOVELTY]
**Statement.** Let the conflict relation be MSO-definable on ordered trees: there is an MSO formula φ(x,y) with G_T = {{s,t} : T ⊨ φ(s,t)} for all T in an MSO-definable class 𝒯. If k* := sup_{T∈𝒯} χ(G_T) < ∞, then there is an MSO-definable marking with exactly k* values that properly colours every G_T. If k* = ∞, no marking with a finite inventory exists in any class (GLOBAL included).
**Proof.** The relation "X₁,…,X_{k*} is a partition of the slots into independent sets of G_T" is MSO-definable: ψ(X̄) := partition(X̄) ∧ ∀x∀y (φ(x,y) → ⋀_a ¬(x∈X_a ∧ y∈X_a)). By hypothesis ψ is satisfiable in every T ∈ 𝒯. On finite ordered trees the document (pre-)order ≺ is MSO-definable, hence so is the lexicographic order on tuples of sets: X̄ <_lex Ȳ iff there is a node v and an index a such that (v ∈ X_a ↔ v ∉ Y_a), with v the ≺-least node at which some component differs, and (v,a) ordered lexicographically with v ∈ Y_a. The lexicographically least solution is defined by χ(X̄) := ψ(X̄) ∧ ∀Ȳ (ψ(Ȳ) → ¬ Ȳ <_lex X̄), which has exactly one solution in each T. Then φ_a(s) := ∃X̄ (χ(X̄) ∧ s ∈ X_a) defines the marking. Finite inventory needs ≥ χ(G_T) values for each T, so k* is optimal; if k* = ∞ no finite inventory suffices. ∎
- 言語学的意味: 標識が木全体の**有限状態**的性質に依存してよいなら、局所性は在庫の大きさを一つも増やさない。分離を生むのは、もっと強い局所性（自然言語の格は通常それ）だけ。
- 既知性: 有限の順序構造での MSO 一様化は、定義可能な整列順序からの標準的な系（Lifsches & Shelah の「定義可能な整列順序をもつ木は選択関数をもつ」と同じ原理）。MSO 定義可能な再ラベル付けが有限状態（二回走査）で計算できることも既知とみなす（書誌は本ラウンドで未照合）。

## 2. Theorem A2（厳密に局所的な格は節をまたぐ混同を解消できない）[PROVED; 初等的]
**Statement.** Consider chains of d clauses (all clause edges labelled c), K slots per clause, and scrambling window s ≥ 1 (slots in clauses i, j conflict iff |i − j| ≤ s). For every fixed w, no SL_w marking (with any inventory) is proper for all d; precisely, SL_w is proper on the d-chain iff d ≤ w + 1. For s = 0 (clause-bounded scrambling) SL_0 with K marks (role only) is proper for all d.
**Proof.** The SL_w type of slot (i, r) is (min(i, w), r). If d ≥ w + 2, the slots (w, r) and (w+1, r) have the same type and conflict (|w − (w+1)| = 1 ≤ s). If d ≤ w + 1, all types (i, r) are distinct. For s = 0 conflicts are inside a clause, where roles differ. ∎ 計算でも d ≤ 6 で確認（`code/a1_local_vs_global.py`）。
- 一方、**SEQ の mod-(s+1) 計数** μ(i, r) = (i mod (s+1), r) は χ = K(s+1) 個の標識で全ての d に対して正しい（A1 の具体化）。厳密局所と有限状態の間には「有限 vs 不可能」の分離があるが、その理由は単に「局所型が深さを見分けられない」ことである。
- 言語学的意味（モデル内）: 格が支配述語と役割だけで決まるなら、同じ型の節が繰り返す構造では、**節をまたぐスクランブリングは格だけでは決して曖昧性を解消されない**。強い保証 (a) の下では、スクランブリングを節内に限る（語順の局所性）か、別の手がかりが要る。

## 3. Theorem A3（無制限の混同: 対数 vs 線形）[PROVED; 単項ポンピング]
**Statement.** Chains of d clauses, unbounded scrambling (all Kd slots pairwise conflict), output alphabet size q ≥ 2.
(i) GLOBAL: minimal maximum mark length = ⌈log_q((q−1)Kd + 1)⌉ − 1 = Θ(log d).
(ii) SEQ with state set Q: every proper marking has maximum length ≥ (d − 1 − 2|Q|)/|Q|, for every K ≥ 1.
(iii) HOM (case stacking, h(c) of length 1): maximum length d − 1 + ⌈log_q K⌉ + O(1) suffices.
Hence stacking is optimal among sequential markings up to the factor |Q|, and every sequential marking is exponentially longer than the global optimum.
**Proof.** (i) counting of words of length ≤ ℓ. (ii) Fix a role r and consider the path words c^i r, i = 0, …, d−1, which must receive pairwise distinct marks. Reading c^i, the deterministic transducer's state sequence is eventually periodic with preperiod a ≤ |Q| and period p ≤ |Q|; let y be the output emitted along one period. If y = ε, the mark of c^i r for i ≥ a depends only on (i − a) mod p, so at most a + p ≤ 2|Q| distinct marks occur — impossible when d > 2|Q|. If |y| ≥ 1, the output after c^i has length ≥ ⌊(i − a)/p⌋ ≥ (i − 2|Q|)/|Q|; take i = d − 1. (iii) μ(i, r) = c'^i · code(r) with a fixed code of the K roles of length ⌈log_q K⌉. ∎
- 計算（|Q| ≤ 2、出力 {0,1}、全変換器の総当たり、d ≤ 10）: 最小の最大長 = 0,1,1,2,2,3,3,4,4,5（≈ ⌈(d−1)/2⌉）、大域最適 = ⌈log₂(d+1)⌉ − 1 = 0,1,1,2,2,2,2,3,3,3、積み重ね = d − 1。下界 (ii) と矛盾しない。
- [CONJECTURE] 二方向（MSO 文字列変換）でも Ω(d) — 未証明。

## 4. 自明性・循環性・非対称性の試験（§5 の 1–3, 5）
- 自明性: A1 の基準値は彩色数そのもの（Witsenhausen）。A2 は局所型の数え上げ、A3 は単項ポンピング。**どれも既知の道具の直接の帰結**。
- 循環性: 局所性クラスは言語学から独立に定めた（SL = 支配述語と役割、HOM = 積み重ね）。ただし「同型の節が繰り返す」一様な連鎖という最悪ケースを選んでいる。自然言語の節は動詞が異なり、動詞の語彙が手がかりになる（語彙漏洩を許せば分離は消える）。
- 非対称性: 語順側は「スクランブリング窓 s」で、形態側は「局所性クラス」で制約した。両側とも意味だけから決まり、語順は標識を見ない。会計は対称。
- 深さ: A2・A3 は全ての d について証明。

## 5. ルート A の判定
**[FAILED ROUTE as flagship]**: 局所／大域の分離は (i) 有限状態局所性では存在せず、(ii) 厳密局所性では「局所型が深さを見分けない」という自明な理由で生じ、(iii) 無制限の混同では単項ポンピングで決まる。いずれも Shannon/彩色/有限オートマトンの既知の言い換えで、依頼書が禁じる「深さによる作為的な分離」に近い。
**ただし一つだけ残る言語学的な観察**: 自然言語が実際に使う節所属の標示は積み重ね（HOM）や complementizing case であり、有限状態として最も安い mod 計数（深さの偶奇で標識を変える）は報告がない（文献未調査 — 未確認）。もしこれが一般的に正しければ、「形態の局所性クラスは有限状態ではなく準同型的である」ことを示唆する。ただしこれは観察であって、今回の定理から導かれる予測ではない。
