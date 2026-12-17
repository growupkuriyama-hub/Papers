# Monadic obstruction: typed thickness is not evidence

**PROVED.** Cyclic non-LG observers can have exponentially large raw
typed thickness with constant ordinary thickness. This does not
contradict the cyclic rank-zero result and is not a counterexample to
monadic H(C).

Take a unary identity (a), a unary constant-zero reset (r), and
a leaf (ell) of value 1. The only bad identity is (e=mathrm{id})
and (C_e={a^j:jge1}). Let the monadic nonterminals generate
the word contexts (V_0={a}) and
(V_i=V_{i-1}V_{i-1}cup{r}), with start (V_i[ell]).
The composition rule uses two operands, and the optional reset is
a nullary template of cost 1. Each (V_i) for (ige1) has
an ordinary size-one witness (r), but its only identity-typed
yield is (a^{2^i}). Presentation size is linear, ordinary thickness
is bounded, and the raw representative *required to be a yield*
has exponential size. The grammar is not a rank-zero grammar.

**REFUTED (using these particular languages as typed evidence
witnesses).** At level two the words are
(aaaa,aar,raa,rr,r). The equal-output ground plugs
(r[ell]) and (rr[ell]) share the empty context. Prefix (aa)
accepts the first and rejects the second, so the language is not
even canonically substitutable in sort zero. A proof of the actual
monadic upper must use distributional equivalence on targets in the
class. Raw grammar shortening alone cannot prove it.
