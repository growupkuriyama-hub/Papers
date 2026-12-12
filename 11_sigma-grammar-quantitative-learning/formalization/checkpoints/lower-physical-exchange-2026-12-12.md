# Paper 11: arbitrary literal cuts and encoded substitutability

Working base: 15521cfe382d124bc6439c2b9dcf0f43124bb209 (PR #351).
The current lower-bound manuscript proof is unchanged.

- A factor with two tokens splits into two distinct boundary codewords
  and the complete codewords between them. A right cut exactly on a
  block boundary uses the full preceding block.
- At each cut the side that contains the token determines the correct
  codeword. The shared exterior and the alternate occurrence of the
  original factor supply the compatible complementary fragment.
  Glue constructs a literal concatenation of the original codewords.
- Recover the token lists of the actual raw splice. They match the
  logically exchanged source word, so source acceptance yields literal
  membership and hence unrestricted substitutability. The equal-source
  branch uses cancellation to show literal equality of the factors.

Next: verify singleton deletion by the output filter, the exact
grammar sizes and thicknesses, and the complete necessity theorem.
Only Lean files and checkpoints changed.
