# Four-carrier and small-column exact finite checks

Executed the companion Node.js script for n=2–8 with four deterministic group choices per n (some choices repeat for n=2). Every selected set of four witnesses reached all live states of the minimized exact code trie. The learned DFA in all runs was **language-equivalent** to the target code trie, verified by full product reachability, beyond examples seen. The experiment uses all tokens appearing in the target plus one absent representative (all absent tokens have zero rows in every use). Numbers of original MQs are measured for this implementation including its full unoptimized consistency comparisons, counting distinct canonical queries only. This checks selected positive batches, not random-order probability or arbitrary-size families.

| n | Target words | Live states | Witness words | Max original MQs in four checked batches | Product states |
|--:|--:|--:|--:|--:|--:|
| 2 | 32 | 19 | 4 | 1627 | 90 |
| 3 | 64 | 25 | 4 | 2748 | 210 |
| 4 | 128 | 31 | 4 | 4158 | 482 |
| 5 | 256 | 37 | 4 | 5858 | 1090 |
| 6 | 512 | 43 | 4 | 7848 | 2434 |
| 7 | 1024 | 49 | 4 | 10128 | 5378 |
| 8 | 2048 | 55 | 4 | 12698 | 11778 |
