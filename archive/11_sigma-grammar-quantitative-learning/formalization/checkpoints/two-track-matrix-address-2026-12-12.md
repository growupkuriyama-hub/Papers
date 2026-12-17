# Computed matrix addresses on literal binary work cells

A generic finite bank-command dispatcher selects the next command
from the current control, the outgoing flag, the input symbol and a
finite choice. The jump happens only after a verified command exit.
The dispatcher can reuse the same bank over loops.

- `drive_command` and `LiveRun.compiled` implement finite live
  command traces by literal binary tape moves. The work bound is
  global across the entire trace, not a sum of per-command budgets.
  These are forward statements about verified live runs; they are not
  yet an arbitrary-branch soundness theorem for a full interpreter.
- `compiled_multiply_add` proves repeated decrement/conditional
  return/add using a zero column. Starting with V, B, A in the count,
  addend, and accumulator, respectively, the loop reaches its
  continuation with A+VB under the non-wrap bound. The input head
  and all columns except count and accumulator are preserved.
- `compiled_matrix_address`: from i, K, and j+1 in separate columns,
  compute 1+Ki+j. Every data position fits in the width that holds
  the length R*K of the whole row-major matrix. No multiply or
  random-input-read instruction is assumed.
- Machine-level finite tests cover zero count, zero width, exact
  nonwrap results, and an overflow that must *not* be interpreted as
  the ordinary integer sum.

## Next checkpoint

Compose the computed address with the actual matrix lookup. For a
universal splice at a controller continuation, lift each command's
first exit into a bounded BeforeExit trace for a predicate on driver
nodes. Keep the old node throughout the command, switch only after
its done flag, and stop at the first visit to node 2 of multiplyAdd.
This supplies an exact FirstExit and allows the already proved
bounded linker to attach the physical matrix read. Then connect the
whole counting algorithm, including encoding, arbitrary-branch
soundness, and the uniform logarithmic bound. No full standard
binary counting theorem claimed. Manuscript and PDFs are unchanged.
