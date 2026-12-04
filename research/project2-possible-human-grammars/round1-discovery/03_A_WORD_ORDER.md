# 03 — Candidate A: 語順普遍性の数学的説明

## 0. 研究質問（一文）
選択連鎖（各要素が次の要素の主要部範疇を選択する構文。例: Dem>Num>A>N、動詞群 V1>V2>V3）の語順として可能なものと不可能・稀なものを分ける原理は何か、そしてそれは独立に動機づけられた文法・処理の原理から導けるか。

既知の現象（正例・境界例・反例を分ける）:
- 正例: U20 の Cinque 14 順序（全て Dryer 2018 で優勢順序として出現）。オランダ語方言 3 動詞群の 123, 132, 231, 312, 321。
- 境界例: Dryer で少数出現する 1324 (Dem-A-Num-N, 3言語), 2134 (Num-Dem-A-N, 2), 4213 (N-Num-Dem-A, 1)。Shupamem（Nchare 2012）の言語内 19 順序。Abels 2016 の 4 動詞群で弱く確認される f=2143, h=4213, m=1324。
- 反例候補: Dryer の 2413 (Num-N-Dem-A) 5言語（Steedman は分析上の理由で退ける）。

## 1. 記法
命令ラベル 1..n（1 が最上位。U20 では 1=Dem, 2=Num, 3=A, 4=N）。語順 π は左から読んだラベル列。pos_π(x) は位置。パターン包含は通常の意味。Av(B) は B の全パターンを避ける順列の集合。

**純一階 CCG の連鎖モデル**（S&S 2021 §3.4 の設定）: 語 k<n は範疇 X_k |_k X_{k+1}（d_k∈{/,\}）、語 n は X_n。導出 = [1,n] の二分括弧付け T。節点 ν=([i..k],[k+1..j]) で左（命令上位）が関数子、d_k='/' なら関数子が前。j=n なら適用（> / <）、j<n なら合成で、d_k=d_j なら調和（>B / <B）、異なれば交差（>B× if d_k='/', <B× if d_k='\'）。構成素 [i..j] (j<n) の範疇は X_i |_{d_j} X_{j+1}。
L_n(R) := {π(T,d) : すべての節点の規則が R に入る}。

## 2. 結果

### Lemma A.1 (gap-sign invariance) [PROVED IN THIS RUN]
*Statement.* For every slash vector d and every derivation T, in π(T,d) we have pos(k) < pos(k+1) iff d_k = '/', for every 1 ≤ k < n.
*Proof.* Exactly one internal node of T splits the gap between k and k+1 (the least common ancestor of the leaves k and k+1); k lies in its left part and k+1 in its right part. Each part occupies a contiguous block of positions (induction on T), and the left part precedes the right part iff d_k='/'. ∎

*Corollary A.2* [PROVED; 計算で n≤7 確認] L_n(all rules) restricted to slash vector d equals Sep_n ∩ {π : IDes(π)=d}, where IDes(π)_k = [pos(k)<pos(k+1)]. Hence Sep_n is partitioned into 2^{n−1} "fibres". （包含 ⊆ は補題、⊇ は S&S Thm 2 で π を導く語彙の d が補題により IDes(π) に限られることから。）単一語彙で順序が一つに決まるのは d が定数のとき、すなわち 1234…n と n…21 だけ（n=4 で計算確認、一般の n では「d が符号を変える箇所で二通りの括弧付けが k と k+2 の相対順序を変える」ことから。ここは証明の概略のみ [CONDITIONAL: 細部未記述]）。

言語学的意味: 命令上で**隣接する**要素対（Dem–Num, Num–A, A–N）の相対順序は語彙で固定され、**非隣接**対の相対順序だけが導出（合成による括弧付けの変更）で変わり得る。

### Theorem A.3 (rule subsets ↦ classical classes) [PROVED IN THIS RUN except where marked]
For every n ≥ 1:
1. L_n({>,<}) = L_n({>,<,>B,<B}) = Av_n(213, 312), of size 2^{n−1} (the "mirror" orders of the fixed hierarchy).
2. **L_n({>,<,<B,>B×}) = L_n({>,<,>B,<B,>B×}) = Av_n(213)**, of size C_n (Catalan).
3. L_n({>,<,>B,<B×}) = L_n({>,<,>B,<B,<B×}) = Av_n(312) (mirror image of 2).
4. L_n(all six rules) = Av_n(2413,3142) = Sep_n [KNOWN: S&S 2021 Thms 1–2].
5. [EXPERIMENT ONLY, n ≤ 7] |L_n({>,<,>B×})| = |L_n({>,<,>B,>B×})| = 1,2,5,13,34,89,233 (odd-indexed Fibonacci); |L_n({>,<,<B×,>B×})| = 1,2,6,20,70,252,924 (central binomial); |L_n(all but one harmonic rule)| = 1,2,6,21,80,322,1347 (sequence not identified in this run).

*Proof of 2, inclusion "⊆" (no <B× ⇒ 213-avoiding).*
Suppose π = π(T,d) uses no <B× and contains 213: labels a<b<c with pos(b)<pos(a)<pos(c). Let ν be the least common ancestor of {a,b,c} in T, splitting gap k, with children L=[i..k], R=[k+1..j]. Since L, R are label intervals and a<b<c, either (i) a∈L and b,c∈R, or (ii) a,b∈L and c∈R.
(i) L and R occupy two contiguous position blocks, so a is before both b, c or after both — contradicting pos(b)<pos(a)<pos(c).
(ii) c∈R comes after a,b∈L, so L precedes R: d_k='/'. Let μ be the least common ancestor of {a,b} (a node inside L) splitting gap k' with a ≤ k' < b; since b precedes a, d_{k'} = '\'. Walk up from μ to L: P_0=μ ⊂ P_1 ⊂ … ⊂ P_r = L. Right endpoints r(P_s) are non-decreasing and end at k. Whenever r(P_{s+1}) > r(P_s), P_s is the left child of P_{s+1}, so P_{s+1} splits gap r(P_s). Let e_0<e_1<…<e_m be the distinct right endpoints (e_0=r(μ), e_m=k). Then for each t<m there is a node Y_t on the path splitting gap e_t with right endpoint e_{t+1}. All these nodes and μ have right endpoint ≤ k < c ≤ n, so they are composition nodes. μ uses <B× iff (d_{k'}, d_{e_0}) = ('\','/'); Y_t uses <B× iff (d_{e_t}, d_{e_{t+1}}) = ('\','/'). The sequence d_{k'}='\', d_{e_0}, …, d_{e_m}=d_k='/' starts with '\' and ends with '/', so some consecutive pair is ('\','/'), i.e., some node uses <B×. Contradiction. (>B is never used in the argument, so the inclusion holds with or without >B.) ∎

*Proof of 2, inclusion "⊇" (every 213-avoider is derivable with {>,<,<B,>B×}).* Induction on n; n ≤ 1 trivial. Let π ∈ Av_n(213) and write π = σ 1 τ. If x∈σ, y∈τ, x<y, then (x,1,y) is a 213 occurrence; hence every label of σ exceeds every label of τ, i.e., labels(τ) = {2..m}, labels(σ) = {m+1..n}, and σ, τ avoid 213. By induction take derivations (T_τ, d_τ) of τ on the chain [2..m] and (T_σ, d_σ) of σ on [m+1..n] using only {>,<,<B,>B×}.
- σ, τ both nonempty: T = [[1 T_τ] T_σ], d_1='/', d_m='\', other slashes from d_τ, d_σ. Root: application ('<' since d_m='\'), giving σ before [1..m]. Node ([1],[2..m]): composition with (d_1,d_m)=('/','\') = >B× ∈ R, giving 1 τ. Nodes of T_τ with right endpoint m were applications in the stand-alone derivation; now they are compositions with d_m='\', hence <B (if their split slash is '\') or >B× (if '/') — both in R. Other nodes of T_τ and all nodes of T_σ keep their rules.
- τ empty: π = σ 1, root ([1],[2..n]) with d_1='\', rule '<'.
- σ empty: π = 1 τ, root with d_1='/', rule '>'.
∎

*Proof of 3.* Reversing π and flipping every slash maps derivations to derivations, swapping > ↔ <, >B ↔ <B, >B× ↔ <B×, and maps 213 ↔ 312. ∎
*Proof of 1.* "⊆": no crossed rule, so by 2 and 3 π avoids 213 and 312. "⊇": in Av(213,312) the label 1 is at an end (else b 1 c is 213 or 312); recursing gives the right-branching tree with applications only. Size 2^{n−1}. ∎

**計算検証**: (2),(3) は n ≤ 8 で全列挙一致（E2c）、全規則集合の像は n ≤ 7 で E2b。

### Corollary A.4 (three accounts coincide on chains) [PROVED for (a)⇔(b)⇔(d); (c) at n=4 only]
On a selection chain the following sets coincide:
(a) L_n({>,<,<B,>B×}) — CCG without backward crossed composition;
(b) orders that Knuth's single stack sorts into the bottom-up interpretation order n, n−1, …, 1 (Medeiros-style stack-sorting) — because sortable-to-increasing ⇔ Av(231) [KNOWN, Knuth], and complementation x ↦ n+1−x maps 231 to 213;
(c) at n=4: Cinque's (2005) 14 attested U20 orders (= Medeiros's set; verified by computation, E3);
(d) Av_n(213).
At n=3 the set is all orders except 213, which is exactly the one three-verb-cluster order reported absent in Dutch dialects (Barbiers, Bennis & Dros-Hendriks 2017; Dros-Hendriks thesis) with 1 = highest verb.

言語学的意味（専門外向け）: Steedman の CCG 理論と、Cinque/Abels–Neeleman の「N を含む構成素の左方移動」理論と、Medeiros の「単一スタックの処理器」理論は、選択連鎖の上では **CCG の規則一つ（後退交差合成）の有無**という一つのスイッチの両側として同じ数学的対象に並ぶ。U20 の非対称性（前置修飾語は固定順、後置は可変）は Sep からは出ない（Sep は左右反転で閉じる）が、Av(213) は左右非対称であり、その非対称性は「後退交差合成の欠如」と同値。

### Proposition A.5 (fixed-hierarchy block degree) [PROVED IN THIS RUN; elementary, likely folklore]
Let wfix(π) = max_k blocks_π({k,…,n}) (block degree of the chain dependency tree). Then wfix(π) ≤ k iff π avoids every pattern of length 2k+1 whose odd positions carry the k+1 largest values and whose even positions carry the k smallest values; there are (k+1)!·k! such patterns. For k=1: Av(213,312); for k=2: 12 patterns of length 5 (計算で n≤9 の基底と一致).
*Proof.* If some suffix {m..n} has ≥ k+1 blocks, pick one element in each of k+1 blocks and one element (label < m) in each of the k gaps between consecutive chosen blocks: this is such a pattern. Conversely an occurrence with large values ≥ x and small values < x gives ≥ k+1 blocks for the suffix {min large..n}. ∎
帰結: TAG 的な「固定階層で block-degree ≤ 2」は n=4 で **24 順序すべて**を許す（E1）。TAG の強生成能力は U20 に何の制約も課さない（S&S §6 の 2413 の指摘と整合）。

### A2 の幅 wfree [EXPERIMENT ONLY / 新規性主張しない]
- wfree=1 ⇔ 分離可能（n≤8 で確認、[KNOWN]）。
- |wfree ≤ 2| = 1,2,6,24,120,718,4950,37888,311704 (n=1..9)。n ≤ 5 では全順列。最初の制限は n=6（基底 362514, 415263）。長さ 9 までの基底は 2+16+20+4 = 42 個、有限か不明。単純順列を n=4..9 で 2,6,44,280,1862,12570 個含む。
- 逆元で閉じない（n=6 で 2 個、n=7 で 88 個の差）。反転・補で閉じる。→「意味側で連続・文字列側で ≤2 塊」（LCFRS fan-out）と「文字列側で連続・意味側で ≤2 断片」（逐次処理の断片数）は n≥6 で異なるクラス。
- 言語学的評価: 4 要素データでは何も判別しない。6 要素以上の自由な連鎖語順のデータは事実上ない。**A2 の幅は言語学的に検証不能に近い** → [FAILED ROUTE as the main line]。

## 3. 経験的検証（E3, Dryer 2018, 576 言語）

| クラス | |C| | C 内の出現順序 | 違反（言語/属/語族） | C 外の出現順序 | C 内の未出現 |
|---|---:|---:|---|---|---|
| Mirror = Av(213,312) | 8 | 8 | 96/53/30 | 10 順序 | なし |
| **Av(213)**（Cinque=Medeiros=CCG−<B×） | 14 | 14 | 11/8/6 | 1324, 2134, 2413, 4213 | なし |
| Sep（Steedman） | 22 | 17 | 5/3/2 | 2413 | 2143, 2314, 3124, 3214, 3241 |
| wfix≤2（TAG 連鎖） | 24 | 18 | 0 | — | 6 |

- Sep が Av(213) に加えて許す 8 順序のうち、Dryer の優勢順序に出るのは 3 つ（1324, 2134, 4213、計 6 言語）。残り 5 つは Shupamem の言語内変異としてのみ支持。
- 2413 の 5 言語のうち、Yapese と Kilivila について Dryer 自身が「形容詞は動詞ではない」とコード化（Table 3/4/7）。Steedman の反論（形容詞は関係節・コピュラ構造）は「非動詞的だが関係節標識付き」という可能性を残すので**決着していない**。
- [EXPERIMENT ONLY, post hoc] 22 分離順序上で log(1+属数) と各量の Spearman: wfix で 0.62、ファイバーサイズで 0.41、反転数最小で 0.34（小さいほど頻度高）。固定階層への同型性（mirror）が頻度を最もよく予測するのは既知の知見（Culbertson ら）と整合。

## 4. 純 CCG の言語内予測の反例 [COUNTEREXAMPLE]
「言語内の語順集合 = ∪_{d∈箱} G(d,R)（R は言語全体で固定）」という純モデルの強い予測は、Shupamem の 19 順序で**偽**: 64×27 通りの (R, 箱) のどれも 19 を正確に生成しない。最も近いのは全規則・全箱で、ちょうど Shupamem に無い分離順序 1423, 4123, 4213 を過剰生成する（E2）。Steedman 自身の分析は素性 ±F 等を使い、(28t) を未解決としている。→ 言語内変異の予測には語彙素性が必須で、純モデルの「箱閉包則」は採用しない。

## 5. 失敗したルート
- [FAILED ROUTE] 逐次処理の「未統合断片数」（接頭辞の命令区間数の最大）: n=4 では 2413/3142 と分離順序（例 1324）を区別しない。
- [FAILED ROUTE] ペア順序からの学習: π はペアの相対順序で決まり、刺激の貧困は生じない。学習可能性は 2413 を排除しない。
- [FAILED ROUTE] 「単一語彙で唯一の順序になる」(rigid) を頻度・可能性の基準にする案: 一意になる 14 順序は 1423, 3412, 4132（Cinque 内で計 30 言語）を外し、未出現の 3214 を含む。
- [FAILED ROUTE] C との接続（非分離順序は追加の識別情報を要するか）: 範疇が区別される U20 では役割回復は自明。同範疇連鎖では必要情報は log|S| の数え上げに帰着。

## 6. A の到達点と残る急所
- T1（表現）: 規則部分集合 ↔ 古典的順列クラスの対応（Theorem A.3）。証明済み。数学的には初等的。
- T2（説明）: 「なぜ <B× が無標/欠如か」はまだ説明していない。ただし Cor. A.4 により、文法側の制約が Medeiros の処理側の制約（単一スタック・下から上への解釈）と**外延的に同値**であることを示した。説明の候補は時間の非対称性（左から右への逐次解釈）で、これは左右対称な CCG 規則系には無い唯一の非対称性の源。
- T3（予測）: 二層仮説「核 = Av(213)、周縁 = Sep∖Av(213)（<B× を要する有標）、排除 = 非分離」。予測: 任意の選択連鎖領域で Av(213) の例外は分離可能である。現状データ: 名詞句の例外順序 4 中 3 が分離可能（2413 は係争中）、4 動詞群の弱い例外 f, h, m は全て分離可能、3 動詞群は例外なし。
