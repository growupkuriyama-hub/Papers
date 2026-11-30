# Independent review of Theorem R1
2026-11-30 — ChatGPT (independent mathematical audit)

Base: 66badcdb3defab5c4650aa86911dd5218526ed69.
Sources inspected: research/REVERSE_GAP_EXPLORATION_2026-11-30.md §§9–10; tools/check_one_kernel_frames.py; tools/check_radius_frames.py; main.tex (preliminaries, typed closures, Kernel Reduction Lemma, presentation size). No modification to manuscript or main.

## Verdict: correct with minor repairs (軽微な修正で正しい)

The stated theorem and essential proof are sound. The boundary argument needs explicit whole-word/root and empty-word cases; the posted prompt already repairs the initial-symbol recurrence in §9. More importantly, the following stronger result dispenses with the recurrence and the acyclicity hypothesis and preserves the exact SPP. This is an independent deduction from the author's kernelisation lemma, not a claim of priority.

## 1. Audit of requested points 1–8

1. Acyclicity implies every path has at most n=|N| nonterminal nodes. More generally, for a word of a finite language take a minimum-node derivation tree. If an A-node has an A-descendant, terminalise the side subtrees to get A =>+ u A v. If |uv|>0, pumping inside this successful tree yields infinitely many words. Otherwise u=v=epsilon, and replacing the ancestor subtree by the descendant subtree reduces node count without changing the word. Thus every word has a tree of nonterminal height <=n even for cyclic grammars. This uses finiteness, not the absence of unit or nullable cycles. Deleting arbitrary cycle rules is not justified (e.g. S->A, A->S|a); a subset of rules preserves prefixedness but soundness additionally requires preservation of L. No grammar modification is needed for R1+.
2. Kernelise maximal nonterminal subtrees of positive yield fully contained in the chosen occurrence; keep uncovered terminal leaves. They are disjoint. For a proper nonempty interval the parents of the retained pieces straddle one of the two cuts and are on at most two paths, each with <=n nonterminal nodes. Each has <=rho children, each retained piece has length <=K=max(kappa,1). Empty interval: leave epsilon unchanged. Whole nonempty word: replace the root by its kernel (the root has no parent, a missing case in the prose of (a3)). Exact constituent intervals are included in this argument. Ignore empty-yield subtrees. For rho=0 all generated words are empty and the bound is trivial. The two paths share the root; 2n-1 is a possible refinement, not necessary.
3. Add only the finitely many rules A->k_A. X remains a pre-fixed point; hence the augmented grammar has L(G') subset union_{S in I} X_S=L, and G is a subgrammar, so equality. Adding all X_A also works semantically. The added rules are used for membership only, not for counting depth or bounding rho of the original grammar.
4. Every replaced subtree has yield z in L(G,A) subset X_A, so D(k_A) subset D(z). In any accepting context of the compressed string, restore the recorded occurrences one at a time, using this inclusion. Even epsilon kernels work by recording the concatenation decomposition, not searching the string for an occurrence. Hence D(xhat) subset D(x), without requiring equality.
5. On the dependency DAG, set lambda_B=max({0:B in I} union {lambda_A+|alpha beta|_M : A->alpha B beta}), taking every RHS occurrence separately. Reachability ensures nonempty maximum. Initial symbols may have incoming edges; the prompt fixes the missing case in §9. Longest paths have <=n-1 edges, each of weight <=(rho-1)M when rho>=1. For rho>=1 and n>=1, M=2n rho K. When rho=0 no edges exist and lambda=0. For n=1 acyclic, all rules are terminal and the initial component can use the empty context; original bound zero is correct.
6. The induction in (c) works: e_j[k_j] equals e_{j-1}[xhat_{j-1}] literally as a concatenation, and the context length fits lambda_{sigma_j}. Repeated labels are separate occurrences. r=0 follows from X_A subset F_A, r=1 from the first step. Restore the recorded compressed pieces in any order. Initial empty context is present because k_S in L. Soundness follows after prefixedness.
7. main.tex def:presentation agrees: n,rho,max witness length, separately total length. Original bound gives rho*n*ell <= 2n^2(n-1)rho^3 K. Neither a uniform polynomial cardinality bound nor polynomial total length/time nor 1-FCP is claimed. In the proof all frames of bounded length are allowed; for alphabet size a, their count is at most sum_{j=0}^B (j+1)a^j, not a polynomial guarantee. Theorem A is polynomial vs exponential under this measure (its untyped frame upper bound is O(n^3) for the product, not O(n)); Theorem C concerns total length and is not affected.
8. Typed case holds for every observer s. By main.tex lem:reduction a typed kernel SPP yields the untyped kernel SPP of the same grammar. Apply the result then intersect each component with the corresponding fibre. For R1+ this recovers the original typed SPP exactly. Alternatively direct proof: z and k_A have equal type, D(k_A) subset D(z), and augmented rules are type-consistent.

## 2. Recommended strengthened theorem (R1+): exact short-frame representation

Let G=(N,Sigma,P,I) generate a finite language L; assume a singleton-kernel SPP X_A={k_A}^{RL}, |k_A|<=kappa. Put n=|N|, K=max(kappa,1), B=2n rho K. No acyclicity assumption. For every word t in Sigma*, define D_B(t)={ (p,q) in D(t): |p|+|q|<=B }. Then

    D(t)^L = D_B(t)^L    for every t in Sigma*,
    equivalently D(t) subset D(x) iff D_B(t) subset D_B(x).

In particular C_A=D_B(k_A) gives C_A^L=X_A, preserving G, P, I, the exact SPP, and strong/weak/very weak status. For typed version intersect with the fibre. Use notation ^L here for the context-to-string Galois operator. Useful grammar may be retained as a convenient assumption; the argument actually only needs successful derivation trees and the stated singleton SPP.

Proof. By point 1, choose a minimum-node tree of any accepted word. By points 2–4, for an occurrence of a prefix p (or suffix q), one boundary path suffices. Kernelising all maximal positive-yield subtrees fully contained in that occurrence yields p' with |p'|<=n rho K, preserves acceptance in the surrounding context, and D(p') subset D(p). Treat empty occurrence by the identity and whole word by root replacement. When rho=0 only epsilon occurs.

Given p t q in L, first compress the prefix p to p', leaving t q fixed. Then take a fresh G-derivation of p' t q in L and compress suffix q to q', leaving p' t fixed. Thus p'tq' in L, |p'|+|q'|<=B, D(p') subset D(p), D(q') subset D(q). For any x,

    p'xq' in L => pxq' in L => pxq in L.

The two implications use the respective distribution inclusions. Consequently each context accepting t has a bounded-length context accepting t whose set of admissible fillers is contained in the original context's set. If x is not in D(t)^L, choose (p,q) accepting t and rejecting x; the compressed context also rejects x. This proves equality of the two closures. Reverse inclusion is immediate. If t has no context, both context sets are empty and both closures are Sigma*. QED.

In the original R1 bound, n>=2 and rho>=1 imply B<=2n(n-1)rho^2 K. For n=1 with a useful grammar and a single initial component, X_S=L and C_S={(epsilon,epsilon)} works; rho=0 is trivial (useful nonterminals must all be initial, L={epsilon} in the nonempty case). So original claim follows as well.

R1+ yields rho*n*ell <= 2(n rho)^2 K <= 2(n rho K)^2. The result controls the length parameter, not cardinality or total encoding. Its mechanism is the author's one-directional distribution inclusion, used on the *outside* of the hole rather than on siblings. This avoids recursive budgets and outsider mixing completely. Finiteness cannot simply be removed: KY2017 Proposition 2(i) gives an infinite strong 1-FKP language with no very weak FCP.

## 3. §5(i) / §10.2: multiple kernels

Correct obstruction, with two distinct levels: (a2) already fails for one chosen kernel because only intersection_{k in K_A} D(k) subset D(z) is known. For all simultaneous assignments f to disjoint replaced subtrees, the family of compressed strings has intersection_f D(xhat_f) subset D(x), by restoring one subtree at a time universally over its kernel choices. Each compressed string is accepted in the original accepting context by the SPP, and is short (use max(kappa,1), missing in §10.1). But the next e_j must accept *every* remaining kernel word. Different accepting words can have incompatible parse trees, so there is no established common short replacement. The same issue is visible in R1+: each compressed context may accept a different individual member of K_A, whereas C_A must accept them all. Pairwise inclusion tests do not by themselves determine arbitrary intersections of distributions.

Potential sufficient conditions: (a) all kernels have a member with distribution equal to their intersection, reducing to singleton; (b) synchronized parses of all p k q with a common partition of outside pieces by equal nonterminal labels, allowing the same kernel choices to replace each common piece; an actual existence theorem for such a synchronization is missing. (c) Linear grammars: for arbitrary nonempty finite kernels, no outsider mixing occurs; set budgets by the maximum terminal-side length along reaching dependency paths (nonnegative edge weights; no positive cycle for useful finite-language linear grammars). For A->u B v, d=(p,q) in C_A implies (pu,vq) accepts all K_B by SPP; its length fits the budget, hence accepts F_B. Terminal rules and soundness as usual. Bound <=(n-1)rho, no dependence on kappa; this also handles zero-weight unit cycles by longest simple paths. This is a rigorous restricted multi-kernel extension, not a solution of the general problem.

The §10.2 diagnosis is an obstruction to the specific proof, not a proof that no other construction can work or that every possible counterexample must have exactly that proposed structural shape. §10.1 binary true-sibling observation is valid when the witnessing context is in C_A and budgets count all sibling kernel positions; general arity can universally quantify the other kernel slots via the closure-product identity.

## 4. §5(ii) / §10.3: counterexample audit

For L={ba,aaababaa,bbbbabaa}, explicit context enumeration confirms the quoted truncated sets at lambda=5:
F_B0={b,aaababa,bbbbaba}, F_C1={a,bbbabaa}.
Their product contains a word of length 14 not in L. The true singleton closures of b,a,babaa are respectively {b},{a},{babaa}; the closure of {aaa,bbb} is {aaa,bbb}. However the start kernel is omitted. Since S is the sole initial symbol, X_S=L is required and all its kernel words must be in L. The only member of L of length <=5 is ba, whose full closure is {ba}, not L. Thus the original example is not a valid full presentation with global kappa=5. With a long start kernel (e.g. aaababaa), kappa>=8 and the asserted strict budgets are no longer 5.

Repair: add a fresh terminal c, S->c, and K_S={c}; now L'=L union {c}, D(c)={(epsilon,epsilon)}, X_S=L', all other closures and the failing product unchanged. This is a valid kappa=5 multi-kernel presentation. n=5, rho=5, not 2 (the babaa production has five RHS symbols). The quoted coarse strict bound 100 is not refuted, only the recurrence counting siblings by kappa.

Stronger independent counterexample with ALL kernels singleton:

    S -> B C | b b a | c
    B -> b
    C -> a
    L = {ba,bba,c}
    k_S=c, k_B=b, k_C=a.

Here n=3, rho=3, kappa=1. Full closures X_S=L, X_B={b}, X_C={a} are an SPP (indeed strong). The strict recurrence M=kappa=1 gives lambda_B=lambda_C=1. Only (epsilon,a) is in D(b) with length<=1; only (b,epsilon) is in D(a) with length<=1. Hence F_B={b,bb}, F_C={a,ba}, F_S=L. But bb·ba=bbba not in L. Thus the strict recursion fails even for 1-FKP. It does not refute the numerical bound ell<=(n-1)rho K (here 6), or R1, or R1+. This example is preferable to §10.3 for a warning about the tempting recurrence.

## 5. Random-check audit

Read check_one_kernel_frames.py and imported check_radius_frames.py at the pinned commit. Static inspection, not a rerun of their reported seeds. Independent direct Python enumeration of the three small languages above verified their closures and truncated frame sets. Caveats:
* script selects singleton generators of L(G,A)^{RL}, only weak 1-FKP, not all very weak presentations;
* generator has single initial symbol 0, DAG, RHS 1–3, at most two nonterminals, no epsilon productions, max generated word length 12; misses multiple initial symbols and nullable cycles;
* trees() caps at 200 per nonterminal, so sampled maximum d can underestimate true max tree height;
* random interval test skips empty intervals, though factors() includes epsilon;
* Fs[A] enumerates only factors even when CA empty (mathematically empty context set has extent Sigma*). For actual recurrence M>=kappa, useful reachability and SPP guarantee a short accepting context along a reaching path using sibling kernels, so CA nonempty; zero-budget control can have empty CA and may undercount failures. Explicitly flag empty CA as unsound in useful finite-language nonempty-alphabet case, or handle Sigma* symbolically.
* kappa-mode tests are refuted by the singleton example above; original no-failure observations are empirical, not a theorem.
* For R1+ check equality C_A^L=X_A, not merely SPP, and optionally all pairs of factors for D_B inclusion iff full inclusion. Add fixed regression cases for epsilon, entire root, initial symbol on RHS, nullable/unit cycles and the strict-budget counterexample. No claim that R1+ has been random-tested in this review.

## 6. §5(iii): prior literature and scope

KY2017, LATA pp.77–88, §3 Prop.1 (closure of SPP), Prop.2(i) (strong 1-FKP but no very weak FCP, infinite language), §6 Prop.10 (very weak -> weak FKP by adding kernel productions): https://makotokanazawa.ws.hosei.ac.jp/publications/swvwfckp.pdf . These are directly related, but not a finite-language length-controlled same-grammar conversion. Prop.10 supports the augmented grammar trick, not R1+ itself. The infinite counterexample is a useful reason to emphasize finiteness.

Clark, Eyraud, Habrard (2010), Using Contextual Representations to Efficiently Learn Context-Free Languages, JMLR 11:2707–2744, Def.24 / Lemma25: https://www.jmlr.org/papers/volume11/clark10a/clark10a.pdf . Their FKP uses pointwise domination by some kernel and requires kernels to be yields; relates directly to D(k) subset D(z). It is not the same general multi-kernel notion as KY2017. The lemma builds a finite kernel for learning, not a short-frame presentation.

Yoshinaka (2011), DLT LNCS6795 pp.429–440, §§4–5, and (2012), LATA LNCS7183 pp.538–550, §§6–7, concern dual/mixed learning and efficiencies; 2012 Lemma13 uses a related sequential witness construction, but bounds time in terms of counterexample length and grammar, not frame length in a same-grammar finite conversion. Clark (2016), Testing Distributional Properties of Context-Free Grammars, PMLR57 pp.42–53, §§1–3, compares prevalence/cardinality of FCP/FKP in sampled grammars (mainly infinite languages), not R1+. https://proceedings.mlr.press/v57/clark16.html . Inspected relevant text from project reader 02 v9 pp.210–213,222–226,241–244. Web PDF text was available for KY2017 and Clark et al. 2010; screenshot requests failed with cache miss. This is a targeted literature check, not an exhaustive priority search. No matching quantitative theorem was located; do not claim established novelty or absence of all prior results.

## 7. Manuscript recommendation

Use R1+ instead of R1, in a short subsection immediately after the finite separation discussion or as a proposition with a reference in the introduction. Suggested proof structure: finite-language minimal derivation tree (one paragraph); one-boundary kernelisation (one paragraph); context compression and separation (two paragraphs); typed corollary and size scope (one paragraph). Approximately 1–1.5 pages; a compact version may fit one page. State all quantifiers, exact closure equality, same grammar, finite language, singletons and max(kappa,1). State that neither context count nor total length nor a polynomial-time transformation is guaranteed. Keep strict-recurrence regression counterexample and general k>=2 problem in research notes unless helpful for the manuscript. Prefer the uniform distribution-order corollary as the conceptual message. Do not rename existing main theorems A–C without an editorial decision. The strengthened theorem gives one-sidedness only under the length-based size measure and singleton-kernel assumption. It is not a solution to arbitrary finite kernels.

Suggested English theorem text:
"Let G be a useful CFG generating a finite language L, and suppose that ( {k_A}^{RL} )_A is a sound pre-fixed point with |k_A|<=kappa. Write B=2|N|rho max(kappa,1). Then for every t in Sigma*, D(t)^L=(D(t) intersect {c: |c|<=B})^L. In particular the given SPP is represented exactly by frames of length at most B in the same grammar. The result holds also for typed singleton-kernel presentations, with the corresponding fibre intersections. No bound polynomial in the input parameters on the number of frames or the total length is asserted."

Limitations: paper-specific proof was mathematically inspected and small cases enumerated; no Lean formalisation, no full seed rerun, no exhaustive literature search, and no changes to the paper itself.