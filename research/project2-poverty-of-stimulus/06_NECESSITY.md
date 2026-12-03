# 06 T2：帰納バイアスの必要性 — 保存則と構造相対性

## 1. 定理 C（保存則、等号つき）[PROVED IN THIS RUN]

**Lemma TV.** Let μ_s, μ_H, μ_L be the laws of τ(t) for t ~ ν_s, of τ_H(t) and of τ_L(t) for t ~ ν_c. By F2 they are mutually singular. Put P_H = (1−ρ)μ_s + ρμ_H, P_L = (1−ρ)μ_s + ρμ_L, P_C = μ_s. Then for every n ≥ 0,
  TV(P_H^{⊗n}, P_C^{⊗n}) = TV(P_L^{⊗n}, P_C^{⊗n}) = TV(P_H^{⊗n}, P_L^{⊗n}) = 1 − (1−ρ)^n.

*Proof.* 1 − TV(P, Q) = ∫ min(p, q) dλ for densities w.r.t. a dominating λ. Let S be a set carrying μ_s and null for μ_H, μ_L. On sequences in S^n, the densities of P_H^{⊗n}, P_L^{⊗n} equal (1−ρ)^n times that of μ_s^{⊗n}, and that of P_C^{⊗n} equals that of μ_s^{⊗n}. On any other sequence, at least one coordinate lies outside S; there P_C^{⊗n} has density 0, and P_H^{⊗n}, P_L^{⊗n} cannot both be positive (a coordinate outside S is H-form or L-form, never both). Hence ∫ min = (1−ρ)^n in all three cases. ∎

**Theorem C (conservation law).** Let w_H, w_L, w_C be as in Proposition N with θ_Q = ρ in w_H and w_L. For every (possibly randomized) learner f and every m_D, m_Q,
  P_{w_H}(f = H) + P_{w_L}(f = L) + P_{w_C}(f = C) ≤ 1 + 2(1 − (1−ρ)^{m_Q}),
with equality for the learner f* that answers C if no complex question was observed and otherwise the observed form. Moreover, for every f,
  P_{w_H}(f ≠ H) + P_{w_C}(f ≠ C) ≥ (1−ρ)^{m_Q}.   (C2)

*Proof.* The declaratives have a common law and are independent of the questions (Proposition N(i)), so the joint total variation between any two worlds equals that of the question samples, 1 − (1−ρ)^{m_Q} by Lemma TV. For a Markov kernel f and a ∈ {H, L, C}, |P_w(f = a) − P_{w′}(f = a)| ≤ TV(P_w, P_{w′}). Hence
P_{w_H}(f=H) + P_{w_L}(f=L) + P_{w_C}(f=C) ≤ [P_{w_C}(f=H) + TV] + [P_{w_C}(f=L) + TV] + P_{w_C}(f=C) = 1 + 2TV.
For f*: P_{w_C}(f*=C) = 1 and P_{w_H}(f*=H) = P_{w_L}(f*=L) = 1 − (1−ρ)^{m_Q}, which gives equality. (C2) follows from P_{w_H}(f=H) + P_{w_C}(f=C) ≤ 1 + TV. ∎

計算機検査：ρ ∈ {1/2, 1/10, 1/1000}, m ≤ 7 で最大値を厳密な有理数で計算し、等号を確認。ρ = 1/3, m ≤ 2 では全学習器（3^{3^m} 通り）を総当たりして確認（`code/conservation_check.py`、`ALL EQUAL`）。[EXPERIMENT ONLY の確認つき]

**Corollary C1（バイアスの必要性の量的形）.** μ := m_Q ρ と置く。P_{w_H}(f = H) ≥ 1 − δ なら
  P_{w_L}(f = L) + P_{w_C}(f = C) ≤ δ + 2(1 − (1−ρ)^{m_Q}) ≤ δ + 2μ.
つまり、期待される直接例の数 μ が小さい限り、英語（w_H）で正しく一般化する学習器は、平叙文と単純疑問文の分布が全く同じ二つの反実仮想言語（「線形英語」w_L と「制限英語」w_C）の**両方**で、ほぼ確実に誤る。どの学習器も、どの量の平叙文を与えても、これを避けられない。

**位置づけ**：技術は Le Cam の二点法そのもの（新規性：低）。新しいのは、(a) 三つの世界を同じ記述量・同じ間接証拠の自然な競合として構成したこと、(b) 定数まで一致する等号、(c) 支配する量が μ = m_Q ρ（期待直接例数）という観測可能量であること。Gold 型の結果とは異なり、これは i.i.d. 有限標本の主張であり、ρ > 0 なら m → ∞ で三世界は区別可能になる（必要性は**率**の現象）。ρ = 0（依頼書の (b)）では H, L, C は永久に区別できない。

## 2. 命題 R（構造相対性）[PROVED IN THIS RUN]

**Proposition R.** Let G2′ consist of the NP, RC and VP rules of G1 together with
  S → D N Aux VP,  S → D N who Aux Yc,  Yc → VP Aux VP.
Then (a) L(G2′) = L(G1), both are unambiguous, and there is a yield-preserving bijection between their derivations; hence every PCFG on G1 has a PCFG on G2′ with the same string distribution. (b) Let R_SD be the structure-dependent rule format "front the Aux that is an immediate daughter of S". Then R_SD applied to G1-parses is τ_H, and R_SD applied to G2′-parses is τ_L.

*Proof.* A G1 derivation with simple subject is S → [D N] Aux VP; send it to S → D N Aux VP with the same VP subderivation. A complex one is S → [D N [who Aux₁ VP₁]] Aux₂ VP₂; send it to S → D N who Aux₁ Yc, Yc → VP₁ Aux₂ VP₂. This is a yield-preserving bijection (inverse is evident), so (a) follows from F1 and the unambiguity of the NP/VP part; for PCFG weights give S → D N Aux VP probability 1−p and S → D N who Aux Yc probability p, where p is the G1 probability of NP → D N RC, and keep all other weights. (b) In G2′ the S-daughter Aux is the first Aux of the string in both S-rules (D N and D N who contain no Aux). ∎

機械確認：深さ 2 の全 1,144 文で、G2′ 上の R_SD ＝ 最初の Aux の前置（`code/toy_grammars.py` (b)）。

**系 R1.** 「規則は構造依存である（自分が推定した文法の構造に言及する）」というバイアスだけでは H を選べない。G1 と G2′ は平叙文の分布を全く同じにする（どの PCFG 重みでも）ので、平叙文からはどちらの構造かも決まらない。H を選ぶには **G1 の構成素構造を選ぶ**別のバイアスが要る。

候補となるバイアスの例：
- 代入可能性（Clark & Eyraud 2007）：D ∪ Q_H では「the boy」と「the boy who is swim」が (_, can swim) と (can, swim) の両文脈を共有する。D ∪ Q_L では前者だけを共有し後者を共有しない（同 (d)）。D ∪ Q_L は代入可能でない。 [KNOWN の趣旨。機械確認つき]
- 記述長：下の §3。

## 3. 記述長の差は定数（「Θ(n) の双対性」案の失敗）[PROVED IN THIS RUN（上界の比較のみ）]

| 文法 | 規則数 | 右辺の記号数 |
|---|---:|---:|
| G1 | 6 | 15 |
| G2′ | 8 | 24 |
| G1 ＋ Q_H（Q → Aux NP VP） | 7 | 18 |
| G1 ＋ Q_L を直接書く（Q → Aux D N VP ‖ Aux D N who Yc、Yc → VP Aux VP） | 9 | 27 |
| G2′ ＋ R_SD による疑問文（＝ Q_L） | 10 | 33 |

差は埋め込みの深さに依存しない定数（2 規則・9 記号）。最小文法の大きさの下界は証明していない（`[CONJECTURE]`：D ∪ Q_L の最小 CFG は D ∪ Q_H の最小 CFG より定数だけ大きい）。

**含意**：CFG 記述長による H の優位は数十ビット程度の**定数**で、命題 N により観測データはこの差を一切動かさない。したがって MDL 学習器は H を「永久に、しかし定数の差で」選ぶ。逆に、文字列変換の記述言語（「最初の Aux を前置」が 1 命令）では L が定数の差で優位になる。H と L を分けるのは、**どの記述言語で単純さを測るか**という事前の選択そのものである。

## 4. T2 の成功最低ラインとの照合

> T1 と同じ現象・同程度の記述量で、ある制約の有無によって本質的な学習可能性の差が生じることを示す。

- 定理 C は学習器非依存の下界で、競合三世界は同じ平叙文分布・同じ単純疑問文分布・定数差の記述量。単なる no-free-lunch ではなく、等号つきで、支配量 μ = m_Q ρ が特定されている。
- 「制約の有無による差」：H/L については、タイブレークのバイアスが有れば誤り 0、無ければ（π_H = π_L）誤り 1/2 が全期間続く。H/C については定理 E の閾値 b*（`07`）。
- 弱点：下界の技術は標準的。言語固有の生得知識が必要かどうかは、この定理からは**決まらない**（バイアスの出所は形式的に区別できない。`08` §5）。
