# 08 — Experiment protocol (written BEFORE running; 2026-12-04)

All experiments are deterministic (no random seeds needed except where noted). Python 3 standard library only.
Code lives in `code/`. Outputs are written to `code/out/`. Commands are listed per experiment.

## Conventions

- Command order (Universal Order of Command / natural order of dominance): elements labelled 1..n, 1 = highest
  (for U20: 1 = Dem, 2 = Num, 3 = A, 4 = N). A word order is the sequence of labels read left to right, written
  as a permutation in one-line notation, e.g. Num-N-Dem-A = 2413.
- pos_π(x) = position of label x in π.
- blocks_π(S) = number of maximal runs of consecutive positions occupied by S.

## E1 — width hierarchy on chain linearizations (Candidate A2)

Definitions (fixed before computing):
- wfix(π) = max_{1≤k≤n} blocks_π({k,…,n})  — block-degree of the chain dependency tree 1→2→…→n
  (fixed right-branching hierarchy; = Kuhlmann's block-degree for this tree).
- wfree(π) = min over binary bracketings T of the interval [1,n] (every node of T is an interval [i,j] of
  command order) of max_{[i,j]∈T} blocks_π({i,…,j}).  Computed by O(n^3) interval DP.
- Sep = {π : wfree(π) = 1}. Check against 2413/3142-avoidance (known; Bose–Buss–Lubiw 1998) as a sanity test.

Computation: all π ∈ S_n for n ≤ 9.
Outputs: |{wfree ≤ k}|, |{wfix ≤ k}| for each n, k; minimal excluded patterns (basis elements of length ≤ 9) of
{wfree ≤ 2} and {wfix ≤ 2}; whether these sets are closed under pattern containment (checked, not assumed);
number of simple permutations in {wfree ≤ 2}.
Command: `python3 code/e1_width.py 9`

Pre-stated expectations (to be confirmed or refuted): Sep counts = large Schröder numbers 1,2,6,22,90,394,1806,8558,41586.
No expectation is stated for the width-2 counts; a finite basis is NOT assumed.

## E2 — gap-sign invariance and CCG lexicon fibres (Candidate A, within-language alternations)

Model ("pure first-order CCG over a chain", following Stanojević & Steedman 2021 §3.4): word k (k<n) has
category X_k |_k X_{k+1} with slash direction d_k ∈ {/, \}; word n is X_n. A derivation is a binary bracketing
of [1,n]; node ([i..k],[k+1..j]) is application if j = n, otherwise composition; the left (command-higher)
part is the functor; it precedes iff d_k = '/'. Composition is harmonic iff d_k = d_j, crossed otherwise.
Rule set R ⊆ {>, <, >B, <B, >B×, <B×}.

Claim to be proved in 03 (not assumed by code): the linear order of k vs k+1 equals d_k in every derivation.
Code: enumerate G(d,R) for all d ∈ {/,\}^{n-1}, all 2^6 rule sets R, n ≤ 7; verify the claim; tabulate fibre
sizes |Sep ∩ IDes^{-1}(d)|.
Test T-Shupamem (falsification test of the *pure* model, fixed before looking at which sets are generable):
does there exist a box D = D_1×…×D_{3} ⊆ {/,\}^3 and a rule set R with ∪_{d∈D} G(d,R) = the 19 Shupamem orders
(Nchare 2012 as reported by Steedman 2020: all except c=1423, d=4123, g=2413, h=4213, j=3142)?
Outcome YES or NO is reported either way. Same test for Cinque's 14 (as a single-language set it is meaningless,
so only reported for completeness) — NOT used as evidence.
Command: `python3 code/e2_ccg_fibres.py`

## E3 — Dryer (2018) data vs. candidate classes (Candidate A, empirical)

Data: cldf-datasets/dryerorder @ 9f6b663745555e343239935543387c9f81328890 (CC-BY-4.0), Table1 (576 languages,
one value each). Not redistributed; only aggregate counts and the commit hash are stored.
Classes compared (all defined before looking at the counts per class):
 Mirror (fixed tree, fan-out 1; 8 orders), Sep (22), Cinque-14 (as listed by Steedman 2020: a,b,c,d,k,l,n,o,p,r,s,t,w,x),
 Medeiros (231-avoiding relative to base N-A-Num-Dem), wfix ≤ 2 (TAG-like block-degree ≤ 2 on the chain), all 24.
Statistics per class: #orders, #attested orders inside, #languages/genera/families outside (violations),
#class orders unattested.
Additional check: for the 5 Num-N-Dem-A (2413) languages, report Dryer's own coding of whether the adjective
is a verb (Tables 3/4/7) — bears directly on Steedman's rebuttal.
EXPLORATORY (post hoc, labelled as such): Spearman correlation between log frequency and (i) fibre size,
(ii) inversion count (swap distance to 1234 or 4321, min), (iii) wfix.
Command: `python3 -I code/e3_dryer.py <path-to-dryerorder/cldf>`

## E4 — Candidate C toy achievable-region computation

Finite model: two arguments (agent, patient) with a verb; order distribution over {AVP, PVA, …}; case marking
with ambiguity probability; compute minimal marking information for role-recovery error ≤ ε as a function of
order entropy, by exhaustive search over small deterministic/mixed strategies. Purpose: check whether the
"achievable region" reduces to a known rate–distortion/Fano bound (expected: yes). Command: `python3 code/e4_case_order.py`

## Reporting rule
Only executed experiments are reported in 09. Finite enumeration is labelled [EXPERIMENT ONLY] unless a proof is
written in 03/11. Any change to definitions after seeing output is recorded as an exploratory change.
