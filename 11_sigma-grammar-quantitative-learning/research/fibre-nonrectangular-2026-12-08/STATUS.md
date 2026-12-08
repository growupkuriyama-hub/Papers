# Status: nonrectangular nine-element benchmark — 完了（今回分）

Base main: 27108d3bd8b8684f23638d891b38546669b58ba8 (PR #282). Only new Paper 11 research files; no manuscript, Japanese translation, Lean or submission changes.

- **PROVED:** bounded-lag pure recurrences, including Fibonacci and mixed radix; crossed two-colour doubling via paired cuts; arbitrary branching with a common short-exit group type (nonidempotent allowed).
- **PROVED:** neutral-sentinel and short-context local cochain sufficient criteria; unit-stretch closure with the ordinary-thickness caution.
- **CHECKED-FINITE:** 15,003 lag packings, 17,341 period cuts, 76 crossed packings, 16,000 filler inputs and 2,664 finite candidate grammars. Exactly 1,028 candidates used all four reset pairs, of which 20 passed substitutability in the finite search.
- **OPEN:** unrestricted nine-element classification. No lower-bound family found. The operative gap is packing many same-type short exits into one short accepting context, with enough independent lengths, when no single phase or short-exit type spans the pure parse. General native tree branching is not covered.
- **Resume:** read REPORT.md and CROSSED_DOUBLING.md for the paired returning phase. Generalize the packing to multicolour or unbounded-lag derivations, or exhibit an explicit family evading these criteria with polynomial ordinary thickness.
