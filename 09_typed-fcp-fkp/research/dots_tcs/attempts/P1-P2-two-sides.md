# Short-word separation: best-order stabilization versus robust evidence

**Status:** complete draft for adversarial review; no claim of novelty yet. This is for exact KY2017 Algorithm 1, not an arbitrary learner, and the lower bound concerns syntactic stabilization, not when the recognized language first becomes correct.

Fix the alphabet consisting of the pairwise distinct symbols 0,1,2,3,#,a,z,d,u,v,h,$ and let bar map 0→2 and 1→3 letterwise. For n≥1, define
[
 A_i=\{x\#\overline{x^R}:x\in\{0,1\}^i\},\qquad B_i=\{x\#z:x\in\{0,1\}^i\}
]
for 0≤i≤n. Let t_i=uh^i$ and s_i=vh^i$. Set
[
 L_n=\{z,d\}\cup aA_n\cup aB_n \cup \bigcup_{i=0}^n(t_i A_i\cup s_i B_i).
]
The tags are prefix-free and no other top-level words start u or v. The linear grammar uses nonterminals A_i, B_i for their sets: A_0→#, B_0→#z, A_i→0 A_(i−1) 2 | 1 A_(i−1) 3, B_i→0 B_(i−1) | 1 B_(i−1). Its start chooses z, d, aA_n, aB_n, or one of the tagged alternatives t_i A_i, s_i B_i. The singleton contexts (t_i,ε), (s_i,ε), and (ε,ε) give the **exact** nonterminal languages by their quotients. This is a strong 1-context presentation with r=1, O(n) rules/nonterminals, O(n²) total explicit production and context length, and max target length 3n+3. No observer beyond trivial typing. Applying the one-post-seed-reset lemma gives one polynomial favorable prefix for the same Algorithm 1.

Define a robust positive stabilization witness to be a finite S⊆L such that **every** text has already reached syntactic stabilization at the first stage with S⊆D_i. Stabilization itself is relative to that run: the eventual grammars on different texts need not agree syntactically. This definition does not treat raw waiting time or duplicated inputs as evidence.

**Lower bound.** Fix arbitrary S⊆L_n with |S|<2^n. Choose any small exposure seed S_0 as in the transfer lemma. Construct a prefix consisting of S∪S_0∪{a x # z:x∈{0,1}^n}, except remove d for now; put d next. That last input forces a reset because no earlier datum contained d, hence all earlier rule terminal blocks omitted d. At this reset every context c_x=(a x #,ε) is present, and its quotient is exactly {z,bar(x^R)}. The initial label {c_x} is globally invalid: z∈L_n but bar(x^R)∉L_n, since n≥1 and no target starts with 2 or 3. It is rejected by the sample test if and only if bar(x^R) has appeared as a substring.

Each positive datum contains at most one length-n block entirely over {2,3}. Only aA_n and t_n A_n contain one; aA_n and t_n A_n have exactly the matching block at the end. The fixed seed S_0 can itself test polynomially many blocks. Thus the number of such blocks already seen is at most |S|+|S_0|. For the *sharp* bound |S|≥2^n use the same prefix with S_0 omitted; d still forces the reset. Then some invalid label is still initial when S⊆D_i, and no future reset can make it initial again once the missing test string has appeared. A continuation presenting a suitable word a x # bar(x^R) removes it (or it was removed at an earlier stage after the prefix). Therefore the prefix-end grammar was not stable. Since the first stage containing S is no later than that, S is not a robust witness.

**Fixed-pool workload variant.** Include S_0. By the one-reset lemma's invariant, once d forces a reset with S_0 present, the globally valid exact seed grammar prevents all future resets. At least 2^n−|S|−|S_0| distinct additional positive data are needed before permanent syntactic stabilization; each one removes at most one of these outstanding initial labels. In particular a reset with exponentially many exposure inputs can leave exponentially many remaining test requirements even though all words are short. This is a post-reset test lower bound, not just that the preamble is long. Taking S=∅ gives the comparison between two orders for the same learner and class.

**Open:** strengthen to a semantic-output or model-independent/query-cost statement, or identify a natural alternative that avoids this cost under the same admissible inputs. Candidate labels that never generate their offending string can still force syntactic changes; no semantic overgeneration is proved here. Literature crosschecks on reset/candidate optimization still pending.
