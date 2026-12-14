# Checkpoint 226: the Stage-5 ratio proof in Appendix B.2

Target: Stage 5 at PR #707, both manuscripts. This checks its
new route, not just the old right-action formula.

1. Right multiplication fixes the row of the long prefix.
2. Multiplication by the same external prefix acts on that
   row by one common left multiplier. Cancellation gives
   `(h*x)⁻¹*(h*y)=x⁻¹*y`; neither cancellation changes the
   order of multiplication. The empty external prefix is
   handled separately.
3. Therefore the successive ratio depends only on the last k
   letters of the previous prefix and the new letter.
4. The ordered product telescopes to the full group coordinate
   times the appropriate initial factor. The other two coordinates
   are the row of the length-k prefix and the column of the
   length-k suffix.

The dependencies use the general Rees multiplication formula and
arbitrary ambient semigroup multiplication. The smoke test uses
noncommuting permutations of three points. No manuscript changes.
