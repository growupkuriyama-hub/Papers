# Bounded check for the semantic obstruction

Executed in a V8 JavaScript isolate, exhaustive targets for n=2,…,8 (no randomness). Equivalent reproduction: `node experiments/p2-short-check.js` from the dots_tcs directory. The check enumerates every c_x quotient, the unique epsilon quotient, the providers of the split terminal blocks, and the number of full barred blocks/carriers. It does not simulate all candidate grammars or verify arbitrary n.

| n | Target words | Preamble size without d | Distinct barred tests | Max length |
|---:|---:|---:|---:|---:|
| 2 | 32 | 9 | 4 | 9 |
| 3 | 64 | 17 | 8 | 12 |
| 4 | 128 | 33 | 16 | 15 |
| 5 | 256 | 65 | 32 | 18 |
| 6 | 512 | 129 | 64 | 21 |
| 7 | 1024 | 257 | 128 | 24 |
| 8 | 2048 | 513 | 256 | 27 |
