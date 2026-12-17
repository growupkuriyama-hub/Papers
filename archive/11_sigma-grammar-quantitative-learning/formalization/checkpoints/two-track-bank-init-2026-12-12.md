# Binary initialization of a two-column register bank

The fixed row-stride pass expands each logical cell into a data cell
and a scratch cell, with an explicit finite table and four
head-motion transitions per logical action. For payloads the scratch
bit is reset to zero; delimiters are duplicated. The existing binary
compiler is then applied. Padding is intended for initialization:
the row-stride machine is not used to preserve subsequent caller
writes to the scratch column.

- `four_steps` gives the exact row packet, including reject on invalid
  head moves, and `bounded_expand` counts **every** intermediate head
  position before the binary compiler's independent bound is applied.
- `compiled_bank`: starting from physical blank, the two columns
  receive (input length, 0). The width is exactly W, the bit length
  of n (zero for empty input). Physical work indices do not exceed
  4W+7. The resulting frame matches the two-register ALU layout:
  left delimiter in virtual cell 1, first row in virtual cell 2,
  right delimiter in virtual cell 2+2W. The head exits at cell 0.
- Regressions check the all-prefix bound, actual scratch contents,
  rollover, empty input, and an intentionally invalid width bound.

Next: hand this frame to the ALU (advance two virtual cells after
the initialization exit). Generalize row phases to any **fixed**
number of columns so the bank serves the actual counting registers.
Then connect graph access and the full verifier. The main manuscript
and PDFs are unchanged; class-level NL = coNL remains incomplete.
