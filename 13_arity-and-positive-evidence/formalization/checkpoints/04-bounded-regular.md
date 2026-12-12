# Checkpoint 04: bounded regular codomain and polynomial cardinality

The global aligned scan is now checked. Its potential is the sum
of remaining block counts capped at three. A rare head is consumed;
a frequent head skips to its penultimate remaining occurrence,
leaving exactly two. Each step reduces the potential and contributes
at most three powers of words of length at most c. The final suffix
adds at most one. Choosing one cut per fixed-length block gives the
manuscript bound 9*|A|^c+1.

The fixed shape is precisely the language of a regular expression
that is a fixed power of the union of stars of all bases of length at
most c. The empty base is harmless and pads shorter products. For
each word of length at most n, each nonempty factor base has exponent
at most n. Encoding all factors therefore gives the checked
cardinality bound K*(n+1)^b. The theorem
`P13.uniform_reduction_existence` combines the regular expression,
the polynomial count, length, letters, typing, and every promised
two-hole distribution. The independent-observation form preserves
both types using the product.

This establishes the existence and growth portion of the Uniform
reduction theorem; it is not the polynomial-time algorithm. The
current proof uses classical choices. Next: implement enumeration
of aligned cuts and arbitrary triples, then the length-indexed
prefix/letter table and its metered bound. The grammar completion
and learning results still need their own formalizations.
