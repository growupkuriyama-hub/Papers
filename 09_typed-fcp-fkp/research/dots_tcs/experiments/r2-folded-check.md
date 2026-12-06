# Folded learner finite checks

Ran Node.js on the companion script for n=2,…,8. Constructed the entire original F_n, checked round-trip encoding, minimized the encoded positive trie bottom-up to obtain the number of live states, then ran the table algorithm on a live-cover witness and a larger, reversed-order batch. In each case checked language equality over **all encoded strings** by reachability in the product with the exact finite target trie (not just testing included words). Only tokens occurring in target codes plus one absent representative need be tested; any other token also gives an all-zero row wherever it occurs. The tableCells counter includes invalid internal codes answered directly and is not the number of external MQs. The test does not prove the asymptotic theorem or the bound for every possible batch. Live counts in the tested range are 6n+7; exact equality for every n is not asserted. This script implements the all-suffix initialization in R2-TEX.

Observed results:

```jsonl
{"n":2,"words":32,"live":19,"positiveWitness":11,"witnessOnly":{"split":0,"tableCells":38377,"product":90},"withExtra":{"split":0,"tableCells":44041,"product":90}}
{"n":3,"words":64,"live":25,"positiveWitness":15,"witnessOnly":{"split":0,"tableCells":90585,"product":210},"withExtra":{"split":0,"tableCells":115257,"product":210}}
{"n":4,"words":128,"live":31,"positiveWitness":19,"witnessOnly":{"split":0,"tableCells":180889,"product":482},"withExtra":{"split":0,"tableCells":229073,"product":482}}
{"n":5,"words":256,"live":37,"positiveWitness":23,"witnessOnly":{"split":0,"tableCells":323641,"product":1090},"withExtra":{"split":0,"tableCells":411784,"product":1090}}
{"n":6,"words":512,"live":43,"positiveWitness":27,"witnessOnly":{"split":0,"tableCells":535401,"product":2434},"withExtra":{"split":0,"tableCells":707463,"product":2434}}
{"n":7,"words":1024,"live":49,"positiveWitness":31,"witnessOnly":{"split":0,"tableCells":834937,"product":5378},"withExtra":{"split":0,"tableCells":1117735,"product":5378}}
{"n":8,"words":2048,"live":55,"positiveWitness":35,"witnessOnly":{"split":0,"tableCells":1243225,"product":11778},"withExtra":{"split":0,"tableCells":1626793,"product":11778}}
```
