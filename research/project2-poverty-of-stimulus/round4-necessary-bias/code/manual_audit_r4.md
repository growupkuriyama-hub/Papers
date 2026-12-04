# Manual audit record (Round 4) — single AI rater (Claude), not independent human validation

Samples are the numbered items printed in corpus_r4_output.txt (seed 20261204) and sample_extra_output.txt (seed 20261205).
Criterion for "genuine" is stated per cell. ✗ items with the main reason.

| cell | n auto | sample | genuine | ✗ items (reason) |
|---|---:|---:|---:|---|
| POLAR_CX_AUX (polar Q, complex subject with AUX inside; aux-decisive) | 7 | all 7 | 1 (#6 "Is the ball you were speaking of in the box…") | 1 (predicate), 2 (predicate 'where'-clause), 3,4 (not inverted), 5,7 (tags) |
| POLAR_CX_NOAUX (polar Q, subject with post-head PP/RC, no AUX) | 101 | 40 | 11 (#1,2,3,5,12,27,28,29,32,34,35) | rest: subject is a pronoun/demonstrative with PP in predicate, tags, fragments |
| DECL_CX_AUX (declarative, complex subject with AUX inside a modifier) | 85 | 40 | 31 | 3 (subject 'I'), 8 (fragment), 9 (garbled), 11 (non-finite 'be'), 20 (tag), 22, 24 (parenthetical), 33 (left dislocation), 34 ('do' main verb) |
| DECL_CX_NOAUX (declarative, complex subject without AUX) | 582 | 40 (seed 20261205) | 35 | 7 (parenthetical), 8, 23 (coordination), 30, 36 |
| DECL_MMPOST (declarative, post-head mismatching noun, number-distinctive verb) | 146 | 40 | 21, all with the verb agreeing with the head | quantificational 'a lot of/the rest of' (4,9,11,13,19,24,26,29,31: verb agrees notionally with the complement — not head-diagnostic), coordination (1,3,14,17,25,32,34), garbled (8,15,40) |
| WHQ_MMPOST | 112 | 40 | 33, all agreeing with the head | 1, 3 (number-ambiguous noun), 16 (quantificational), 22, 25 and 37 (invariant "where's/what's" + plural), 40 |
| POLAR_MMPOST | 28 | all 28 | 8 (#7,9,10,13,20,25,26,28), all head-agreeing | rest: mismatching noun outside the subject, coordination, quantificational, tags, fragments |
| EXIST_MMPOST | 20 | all 20 | 13 (#1,2,3,5,9,10,11,12,14,16,17,19,20), all head-agreeing | 4, 15 (quantificational), 6, 7 (not existential), 8 (invariant there's + plural), 13, 18 |
| POLAR_PRE_ADVCL_NOTAG (Round 3 condition (a), polar only) | 84 | 40 | 24 | 9,11,12,16,20,28,40 (two juxtaposed questions), 17 (quotation), 21,22,25,29,31,37,38 (not a fronted adverbial + inverted main clause), 27 (fragment) |
| RECALL: POLAR clauses typed PRON/SIMPLE/OTHER with ≥ 6 tokens | 49,382 | 60 | 0 missed complex subjects | — (rule of three: miss rate < 5%, i.e. < ~2,500 misses in the pool; uninformative as an upper bound) |
