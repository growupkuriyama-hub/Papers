# Reused Paper 11 physical counting support

The files listed below are copied into Paper 13 and build without a
sibling checkout. Their original proof bodies and definitions are
unchanged; imports point to the Paper 13 modules supplying the same
interfaces. The frozen `P11/` snapshot and all Paper 11 files remain
unchanged.

Source revision: `a2267353b2f7153a183ca8489af7ed41995b404e` in the
same repository. The original files are under
`11_sigma-grammar-quantitative-learning/formalization/P11/`.

| Imported file | Original Git blob |
| --- | --- |
| `TwoTrackGuess.lean` | `481843f4c5bbd025a302039c7389b725db6d077a` |
| `TwoTrackGuessCall.lean` | `a3d19a9c59293ceefac4d8f279a958a154f5c39e` |
| `TwoTrackDeterministicCall.lean` | `4e55c8107c88eb1ff529e5010cc395cdcf1df080` |
| `TwoTrackVertexRange.lean` | `10185b516f6cba24d7481f81a89ca0116b69a37f` |
| `TwoTrackVertexGuess.lean` | `7a6111c42ea006ed41969237de7b277bd9346610` |
| `TwoTrackVertexReturn.lean` | `f534e0dac8b814fc4ea9b6251ba86adc9a4573ac` |
| `TwoTrackSequence.lean` | `b7cd7821df2ba18d0cc79ee2331a199468f0821d` |
| `TwoTrackSequenceInverse.lean` | `33c7b152a8bba7c1a139b83113ce442740291c46` |
| `TwoTrackCommandLoop.lean` | `5836c978a827d0d6960f7ee0b319a779ea65b029` |
| `TwoTrackCommandPad.lean` | `eabbb2061ad50291121156d4ea18d50b630feed6` |
| `TwoTrackCommandBoundary.lean` | `f6d463384e6941123087b0ac3a6e1d3cf61da27b` |
| `TwoTrackCommandRefinement.lean` | `077d104889627eedacb748ed18d8c3c1cf698685` |

`PhysicalVertexSelectionSmoke.lean` replays the original test cases
with `#guard` in place of `native_decide`. The new oracle
continuation, seed, and selected-walk move proofs are specific to
Paper 13 and are not copied from the old literal-graph implementation.
