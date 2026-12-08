# Status: nonrectangular nine-element benchmark

Base main: 27108d3bd8b8684f23638d891b38546669b58ba8 (PR #282). Research only.

## Checkpoint 4

- PROVED: bounded-lag frontier theorem, including mixed-radix doubling and Fibonacci, for finite or infinite targets and all raw reset pairs.
- PROVED: arbitrary pure parse shapes with one common short-exit group type; count-congruent filler works for nonidempotent exits.
- PROVED: two further sufficient conditions (ALTERNATIVE_GUARDS.md): short exits neutral between a common idempotent's sentinels; factorability on short accepting context slices rather than on all of L.
- OPEN: arbitrary nine-element grammars may fail all these structural conditions. Next: run finite stress controls, separate the successful cases from the full conjecture, and integrate the report.
