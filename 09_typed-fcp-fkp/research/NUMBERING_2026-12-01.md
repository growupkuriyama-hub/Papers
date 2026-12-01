# 番号の対応：JoLLI 版（db41d9d）→ IJFCS 版（現行）

Lean 側の対応表 `KuriyamaMathlib/PAPER09_COVERAGE.md`（3b9d5c0）と `LEAN_STATEMENT_AUDIT_2026-12-01.md` は JoLLI 版の番号を使っている。下の表で現行の番号に読み替える。両版を pdfLaTeX でビルドし、`.aux` のラベルから機械的に作った（2026-12-01、圧縮後の版で更新）。

| JoLLI 版 | 現行 | ラベル | 備考 |
|---|---|---|---|
| 2.1 | 2.1 | `lem:clark` |  |
| 2.2 | 2.2 | `lem:reach` |  |
| 2.3 | 2.3 | `fact:ky` |  |
| 2.4 | 2.4 | `def:typed` |  |
| 2.5 | 2.5 | `lem:product` |  |
| 4.1 | 2.6 | `lem:nodes` |  |
| 3.1 | 3.1 | `lem:typed-galois` |  |
| 3.2 | 3.2 | `lem:star` |  |
| 3.3 | 3.3 | `def:typed-props` |  |
| 3.4 | 3.4 | `def:presentation` |  |
| 3.6 | 3.5 | `lem:reduction` |  |
| 4.4 | 4.1 | `lem:capture` |  |
| 4.5 | 4.2 | `lem:one-word` |  |
| 4.6 | 4.3 | `thm:general-lower` |  |
| — | 4.4 | `cor:capture-total` | 新規（Lean 未形式化） |
| 4.7 | 4.5 | `thm:deletion` |  |
| 4.10 | 4.6 | `prop:one-kernel` |  |
| 4.2 | 5.1 | `prop:deletion-upper` |  |
| 4.3 | 5.2 | `prop:untyped-frames` |  |
| — | 5.3 | `rem:Hn-total` | 新規（Lean 未形式化、算術のみ） |
| 4.8 | 5.4 | `rem:Ln-sU` |  |
| 4.9 | 5.5 | `prop:culminative` |  |
| 6.5 | 6.1 | `prop:ideal` |  |
| 6.6 | 6.2 | `rem:ideal-examples` |  |
| 6.7 | 6.3 | `prop:mark-total` |  |
| 6.8 | 6.4 | `thm:general-gap` |  |
| 6.9 | 6.5 | `lem:marked-node` |  |
| 6.10 | 6.6 | `lem:mixing` |  |
| 6.11 | 6.7 | `thm:frame-total` |  |
| 6.12 | 6.8 | `ex:flat` |  |
| 3.5 | 7.1 | `prop:learners` |  |
| 5.1 | 7.2 | `lem:rec-kernel` |  |
| 5.2 | 7.3 | `cor:rec-data` |  |
| 5.3 | 7.4 | `rem:rec-data` |  |
| 5.4 | 7.5 | `cor:primal-data` |  |
| 5.5 | 7.6 | `prop:dual-refutation` |  |
| 6.1 | 8.1 | `prop:duality` |  |
| 7.3 | 9.1 | `op:frame-exponent` |  |
| 7.4 | 9.2 | `op:reverse` |  |
| 7.5 | 9.3 | `op:further` |  |
| 1.1 | — | `ex:toy` | 組み替えで削除（archive/2026-12-01_jolli_framing） |
| 5.6 | — | `rem:uniform-known` | 圧縮で削除（archive/2026-12-01_ijfcs_cut） |
| 6.2 | — | `prop:strict-context` | 圧縮で削除（同上） |
| 6.3 | — | `prop:strict-kernel` | 圧縮で削除（同上） |
| 6.4 | — | `prop:weak-not-preserved` | 圧縮で削除（同上、付録の証明も） |
| 7.1 | — | `op:weak-fcp` | 圧縮で削除（同上） |
| 7.2 | — | `op:robust` | 圧縮で削除（同上） |

導入の主定理：JoLLI 版 Theorem A → 現行 Theorem B、C → C。JoLLI 版 Theorem B（観測子の細分化）は主定理から外し、包含関係だけを Proposition 8.1 として残した。現行 Theorem A は新しい一般形（Lemma 4.2・Theorem 4.3・Corollary 4.4）。
