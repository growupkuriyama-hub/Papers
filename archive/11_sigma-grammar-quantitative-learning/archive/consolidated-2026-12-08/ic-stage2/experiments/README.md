# Stage 2 affine lower-bound audit

Proofs (all-level):
- [Actual XOR/XNOR and a unary reset](../proofs/xor_reset.md): compact repair of the
  Stage 1 draft, including the mixed true-spine/side-cut argument.
- [Padding an affine symbol](../proofs/xor_padding.md): one actual affine terminal
  of any arity with at least two essential positions and a distinct
  constant unary reset. The all-\(a\) padding slots have new cuts and
  are treated explicitly.
- [Actual constant branching reset](../proofs/xor_branch_reset.md): the distinct
  reset terminal may have any positive arity. All its continuation
  directions are allowed independently, treating atom mirrors. Its
  last section also allows a distinct nonconstant terminal with a
  constant all-leaf slice, in particular an affine terminal with a
  dummy coordinate.
- [A single affine terminal with a dummy slot](../proofs/xor_same_symbol.md):
  the affine terminal itself provides both roles when it has at least
  two essential inputs and at least one dummy input. Extra active
  inputs use a symmetric perfect tag family. The all-leaf atom and
  all-anchor choice isolate the endpoint exceptions.
- [Fresh padding leaves](../proofs/padded_minor.md): conditional generic
  transfer when all fixed siblings are fresh literal leaf names. It
  is not a transfer for arbitrary fixed siblings or repeated source
  leaves.

Finite regressions (CHECKED-FINITE) are separate. In this directory:

~~~sh
python3 -I verify_xor.py -n 1
g++ -O3 -std=c++17 -Wall -Wextra -Werror verify_xor_fast.cpp -o /tmp/verify-xor
/tmp/verify-xor 2
/tmp/verify-xor 2 1      # ternary affine, third input dummy
/tmp/verify-xor 2 2      # ternary affine, third input essential
/tmp/verify-xor 2 0 1    # binary affine and distinct binary constant
/tmp/verify-xor 2 2 1    # ternary affine and distinct binary constant
/tmp/verify-xor 2 0 2    # binary affine and a distinct binary projection reset
/tmp/verify-xor 2 2 2    # ternary affine and a distinct binary projection reset
g++ -O3 -std=c++17 -Wall -Wextra -Werror verify_xor_same.cpp -o /tmp/verify-same
/tmp/verify-same 1
/tmp/verify-same 2
g++ -O3 -std=c++17 -Wall -Wextra -Werror verify_xor_same_odd.cpp -o /tmp/verify-odd
/tmp/verify-odd             # r=4,t=3, identity-diagonal parity, level 1
~~~

The Python script locates the existing baseline checker relative to
the repo. Packed C++ assigns an ID to each physical ground object,
outside and inside context. It enumerates every accepting incidence,
including each rank-one ancestor/descendant pair and identity cuts.
Distribution fingerprint collisions are checked by exact sorted
incidence-list equality. The counts at level 1 for the ordinary
binary case agree with the baseline Python checker. Both
implementations include a non-substitutable positive control; both
sorts detect it. All orientation choices of each finite target are
included, not merely all-left or all-right variants. The general
all-level proofs do not depend on these regressions.

Additional controls from this directory:

~~~sh
python3 -I check_padding.py
python3 -I check_essential.py
python3 -I check_and.py --quick
~~~

See cyclic/README.md for the three adversarial cyclic searches and
the exact uniform-schema no-go. No test result is used as a surrogate
for an all-level proof.
