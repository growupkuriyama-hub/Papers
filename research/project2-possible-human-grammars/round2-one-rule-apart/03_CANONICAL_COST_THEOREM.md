# 03 — A1: 標準分解木による最小後退交差合成数の完全特徴付け

状態: **[PROVED IN THIS RUN]**（正しさ）／新規性: 数学的には既知の構造（分離順列の分解木と separating tree の対応）からの短い帰結。CCG 特有の量としての公式は文献に見当たらないが網羅検索はしていない → [UNVERIFIED]。
計算検証: 3 実装（区間 DP / 分解木公式 / 全括弧付け総当たり）で n ≤ 8 の全順列（n ≤ 7 は総当たりも）、n ≤ 10 の全分離順列（206,098 個）で不一致 0（`code/r2_a1_cost.py`, 09）。ChatGPT 提案の公式と同一で、提案者の報告した n=3..7 の一致を独立に再現し n=10 まで拡張した。

## 1. Setting (model of Round 1, unchanged)
NOD 1 > 2 > … > n (1 highest). A *derivation* is a pair (T, d): T a binary tree whose nodes are label intervals [i,j] of [1,n] (leaves singletons, root [1,n], an internal node [i,j] split at k has children [i,k], [k+1,j]); d ∈ {/,\}^{n−1}. The word order π(T,d) is defined recursively: at node (i,k,j) the left part precedes iff d_k = '/'. Node (i,k,j) uses application if j = n and composition if j < n; it uses **<B×** iff j < n, d_k = '\' and d_j = '/'.
For π ∈ S_n, c(π) := min #(<B× nodes) over derivations with π(T,d) = π, and c(π) := ∞ if there is none.
This is a model of pure first-order CCG over a selection chain; it is not a model of CCG with type-raising, generalized composition, features, or multi-argument categories.

## 2. Separating trees and the canonical decomposition tree

**Lemma 2.1 (derivations = separating trees).** π(T,d) = π iff (a) d = IDes(π), i.e., d_k = '/' ⇔ pos(k) < pos(k+1), and (b) every node of T is a *position block* of π (its labels occupy consecutive positions). Conversely every T satisfying (b) gives π(T, IDes(π)) = π.
*Proof.* (⇒) (a) is Lemma A.1; (b) by induction on T. (⇐) Induction on nodes: if [i,j] is a block and its children L = [i,k], R = [k+1,j] are blocks, then in π either L entirely precedes R or vice versa, and L precedes R iff pos(k) < pos(k+1) (k ∈ L, k+1 ∈ R) iff d_k = '/', which is what the recursive definition does. ∎

A permutation σ of length ≥ 2 is ⊕-decomposable if σ = α ⊕ β with α, β nonempty (some prefix of positions carries the smallest values), ⊖-decomposable if σ = α ⊖ β. No σ is both: in α ⊕ β the first entry is smaller than the last, in α ⊖ β larger. A permutation is separable iff it is a single point or ⊕- or ⊖-decomposable with separable summands [KNOWN].

**Definition 2.2 (canonical signed decomposition tree D(π)).** For separable π: if n = 1, a leaf. If π is ⊕-decomposable, let π = α₁ ⊕ … ⊕ α_m (m ≥ 2) be its *finest* ⊕-decomposition (cut at every t with max of positions 1..t < min of positions t+1..n); the root has sign '+' and children D(α₁), …, D(α_m). Otherwise π = β₁ ⊖ … ⊖ β_m finest ⊖-decomposition, root sign '−'. Children are listed in **increasing label order** (for '+' this is also position order; for '−' position order is the reverse). Each αₛ is ⊕-indecomposable, hence a leaf or '−'-rooted: signs alternate along every edge between internal nodes. r(v) := largest label below v.

**Lemma 2.3 (separating trees = binary refinements).** The separating trees of π (binary trees satisfying (b)) are exactly the trees obtained from D(π) by replacing each internal node v with children u₁ < … < u_m (label order) by an arbitrary binary tree with leaves u₁, …, u_m in this order, all of whose internal nodes get v's sign; the sign of every node of the result equals its sign in the derivation (positive ⇔ d_k = '/').
*Proof.* "⊇": every node of such a refinement is a union of consecutive children of one D-node, hence a block; Lemma 2.1 applies. "⊆": let T be a separating tree; say its root is positive. Contract the maximal connected set of positive internal nodes containing the root; its frontier consists of blocks B₁ < … < B_m (label order), each a single label or a negative node, and π = π|B₁ ⊕ … ⊕ π|B_m because every contracted node places its left part first. Each π|Bₛ is a point or ⊖-decomposable, hence ⊕-indecomposable, so this is a decomposition into ⊕-indecomposables; such a decomposition must use every cut point of π (a cut inside Bₛ would make π|Bₛ ⊕-decomposable), so it is the finest one: B₁, …, B_m are the root children of D(π). Recurse into each Bₛ (its T-subtree is a separating tree of π|Bₛ). The negative case is symmetric. ∎

## 3. The theorem

**Theorem A1 (canonical decomposition cost).** For every n ≥ 1 and every π ∈ S_n:
- if π ∉ Sep_n then c(π) = ∞;
- if π ∈ Sep_n then
  c(π) = #{ v internal node of D(π) : sign(v) = '−', r(v) < n, pos(r(v)) < pos(r(v)+1) }.
Moreover, refining every negative node of D(π) by the left comb ((u₁ u₂) u₃ … ) u_m and every positive node arbitrarily gives an optimal derivation; the maximum number of <B× nodes over derivations of π is Σ_{v as above} (m_v − 1), m_v = number of children, attained by right combs.

*Proof.* Non-separable: no derivation (Lemma 2.1, or S&S Thm 1). Let π be separable; by Lemmas 2.1 and 2.3, derivations of π are exactly the binary refinements of D(π) with d = IDes(π). Consider a refinement node ν coming from a D-node v with children u₁ < … < u_m; ν covers u_s, …, u_t, splits at k = r(u_q) (between u_q and u_{q+1}) and has right end j = r(u_t).
1. v positive: d_k = '/', so ν is not <B×.
2. v negative: d_k = '\'. If t < m, then j = r(u_t) and j+1 is the least label of u_{t+1}; in a skew sum u_{t+1} precedes u_t, so pos(j+1) < pos(j), d_j = '\', and ν is not <B×. If t = m, then j = r(v) and ν is <B× iff r(v) < n and pos(r(v)) < pos(r(v)+1) — a condition w(v) ∈ {0,1} that depends on v and π only.
Hence cost = Σ_{v negative} w(v) · N(v), where N(v) = number of nodes of v's refinement that contain the last child u_m (the ancestors of u_m inside the refinement). For m ≥ 2, 1 ≤ N(v) ≤ m − 1, with N(v) = 1 for the left comb and m − 1 for the right comb. The refinements of different D-nodes are independent (each node of the refined tree is attributed to exactly one D-node, so nothing is counted twice), so the minimum is Σ w(v) and the maximum Σ w(v)(m_v − 1). Leaves contribute nothing; n = 1 gives c = 0. ∎

**Corollary A1.1 (inherited-sign form).** For a negative node v, let u be the first node on the path from v to the root (v included) that is not the last child (in label order) of its parent. Then w(v) = 1 iff u exists and its parent is positive. (If u does not exist, r(v) = n.) *Proof*: r(v) = r(u) and r(v)+1 is the least label of u's next sibling; the parent's sign decides their relative order. ∎

**Corollary A1.2.** {π : c(π) = 0} = Av(213) (consistent with Thm A.3(2); verified independently by computation for n ≤ 10).

**Corollary A1.3 (algorithm).** Given D(π), c(π) and an optimal derivation are computed in O(n) time. D(π) of a separable permutation can be computed in linear time by known algorithms (substitution / modular decomposition; not re-derived here — [KNOWN, citation to be fixed in 02]); our implementation uses a simple O(n²) recursion. For non-separable inputs the recursion detects failure and returns ∞.

## 4. Worked example: π = 2314
Positions: 2,3,1,4. D(π) = (+ (− (+ 2 3) 1) 4) in position order; in label order the negative node v has children {1} < {2,3}, r(v) = 3 < 4, pos(3) = 1 < pos(4) = 3 ⇒ w(v) = 1. No other negative node. c(2314) = 1. The optimal derivation: [[1 [2 3]] 4] with d = (\, /, /): node ([1],[2,3]) is <B× (d₁ = '\', d₃ = '/').

## 5. What A1 does and does not achieve
- It turns the Round 1 statistic (min #<B×) into an explicit local count on D(π); the proof is short and uses only the classical structure of separable permutations.
- It does **not** by itself explain anything linguistically; it is the T1 layer. The brief anticipated this; A1 is not counted as a flagship success.
