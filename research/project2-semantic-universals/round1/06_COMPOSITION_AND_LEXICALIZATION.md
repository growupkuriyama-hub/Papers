# 06 — Composition and lexicalization (Route C)

## 日本語要約
ルート C は今回**既知結果に還元され、新規命題なし**。単調量化子から FO 定義で作れる意味は有界振動の意味と一致する（Väänänen 1997 定理 8）。「切替点の数 = 単調生成元の必要数」という素朴な命題もこの既知定理の系であり、旗艦にならない。語彙目録の最適性（C★）は、費用関数を固定すると MDL/効率的コミュニケーション（Steinert-Threlkeld 2021）の言い換えに近づき、独立の識別予測を今回は作れなかった。

1. [KNOWN] Boolean closure: CON preserved; MON direction flips under outer negation; CONV = MON↑ ∧ MON↓ (Barwise & Cooper's monotonicity universal is stated for conjunctions of monotone determiners).
2. [KNOWN, Väänänen 1997 Thm 8] Definable from monotone quantifiers ⇔ boundedly oscillating. Elementary special case we re-derived and do **not** claim: a Boolean combination of k right-MON↑ quantifiers has sw_n ≤ k on every row, and with the starting value fixed by f(0,…,0); so *even* is not a finite Boolean combination of monotone quantifiers.
3. [OBSERVATION] Lexical cost vs compositional cost: in our DSL (E6) *between 3 and 6* has size 7 against 3 for *at least 3*; *even* has size 2 (the smallest of all non-trivial targets). Any MDL-style lexicalization criterion that includes a parity primitive therefore predicts *even* to be easy; one that excludes it must justify the exclusion independently. §07 supplies one such independent justification (Weber noise), but only for ANS-verified meanings.
4. [FAILED ROUTE] C★ (characterizing optimal lexica under fixed operations, with a structural separation robust to the cost function) was not attempted beyond the observation that E6 rankings flip when a primitive is added or removed; we did not find a cost-function-free statement.
