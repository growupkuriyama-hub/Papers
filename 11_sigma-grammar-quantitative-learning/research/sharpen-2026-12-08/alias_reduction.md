# Can an old ground tree replace the leaf alias?

**REFUTED for the fixed-anchor replacement**, not for redesigned
three-alias constructions. No manuscript claim changes.

## An observer for which every possible old anchor fails

Use the carrier `{a0,b0,A,B,X,⊥}`. The only nullaries are `a,b` of
values `a0,b0`. The symmetric ternary operation F maps the all-a0 tuple
to A, the tuples with exactly one b0 and two a0 to B, and all other
tuples to ⊥. The binary G maps (A,B) to X and all other inputs to ⊥.
The unary p fixes X and ⊥ and maps every other input to ⊥; the unary z
is constant ⊥. The observer is onto. All translations fix ⊥ and never
decrease the levels {a0,b0}, {A,B}, {X}, {⊥}. Any F- or G-translation
or z strictly raises every non-⊥ input. A positive product containing
such a factor has no other fixed point, and if idempotent it is thus
constant ⊥. A positive product of p alone is p. The only idempotent with
a nongroup local monoid is p, whose local monoid contains p and z.
The reset has to be z and the value to distinguish has to be X.

Every old X-tree has form p^m(G(F(a,a,a),U)), where U is F applied
to two copies of a and one copy of b. The old ground values a0 and b0
can only be realized by their leaves.

## The offending cuts

Fix any such D and any w in W_n. Use three fresh unary prefix symbols
interpreted as p,p,z. Let i be the b-position in U and j a different
position. Let s_i,s_j be the one-hole factors made from F(a,a,a) by
holing i and j, respectively. By symmetry they have the same full
lifted type. Replacing the first child of G in w[D] by Y(a) gives a common
accepting application. Replacing the second child instead by Y(b)
accepts s_i but not s_j: the substitution moves the literal b to
position j. The fresh prefix is unchanged and the old suffix differs
from D, so the resulting tree cannot be another member of
{w'[D]: w' in W_n}. Both cuts are legal one-operand templates.
Thus the unfiltered language fails at sort 1 for every n and k >= 1.

At sort 2 put the first parameter in the remaining third slot of F
in both factors, the second parameter at i or j, and a in the residual
slot. Again the full functions coincide by symmetry. The common plug
is (a,a); the distinguishing plug is (a,b). At any prescribed sort
q >= 1 use arity max(3,q+1), defining F by the all-a0 and exactly-one-b0
tests as above. Put x_q at i or j and the other parameters outside
i,j in identical slots. The common plug uses all a; the distinguishing
plug changes just x_q to b. This terminal arity is not rule arity.

The fresh prefix and the old suffix have an unambiguous boundary. If a
ground accepting context already contains an old terminal, its fresh
prefix, hence its accepted output and uniquely determined ground plug,
are fixed. Otherwise it is a fresh prefix and its allowed plugs are
fresh suffixes ending in D, possibly just D. None can occur properly
inside D. The original word-factor lemma works for these ground
cuts. The counterexample is internal to the anchor and persists even
with clean ground/root parsing: a common mirror plug is not fixed
across all uses of that factor.

As a finite check, in state order a0,b0,A,B,X,⊥ the positive closure has
eight maps: 235555, 355555, 455555, 545555, 554555, 555455, 555545,
555555; the last two are the only idempotents.

## Two unary aliases: outlook only

Identifying the two nonreset glyphs destroys the source parser's phase
information. Different lengths of blocks of one repeated glyph do
not establish phase boundaries or control cuts inside a block. A new
code could use old frames that act as a local identity and have rigid
syntax. No two-unary-alias claim is made.

If the required value already has an old nullary, that leaf does work:
there are no interior cuts, and fresh unary glyphs still isolate the
spine. The counterexample forces the required value to be nonliteral.
