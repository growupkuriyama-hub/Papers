# Checkpoint 255: standard physical nonacceptance-to-DFA compiler

The manuscript target `423ea732` and PDFs `eb465df1` are unchanged.
This closes the physical compiler needed by the standard hardness
argument for Proposition 9.2; it is not a new manuscript claim.

1. `ImplicitGraphCellWriter` passes the prepared configuration
   metadata to the actual graph-record routine at a live DFA cell,
   then produces the correct destination/sink/flag bit. Its protected
   high-register contract is used by the bit emitter.
2. `ImplicitGraphPayload` maintains the exact stored radices and
   configuration count across the physical output ordinal decoder,
   graph query, emission and post-emission increment. The two
   checked ordinal loops output the entire canonical DFA payload;
   the four-field unary footer is then attached by the existing
   physical footer writer. Nothing reads the emitted output.
3. `ImplicitGraphWriter` links the blank-start preparation to that
   exact writer on the actual original input. The bank and all tape
   prefixes fit an explicit affine logarithmic bound. Every successful
   binary run emits the same canonical word, and a successful run
   exists. Together with the checked raw codec and graph semantics,
   `nonacceptance_to_dfa_emptiness` proves the total deterministic
   standard logspace transduction from the complement of **any**
   fixed logspace recognizer's language to literal DFA emptiness.
   It does not assume NL=coNL, hardness, or closure under reduction
   composition.
4. A concrete composition bug was caught before integration:
   the configuration count originally used register 126, which the
   output bit circuit overwrites. It now occupies 80, which the
   actual decoder, query, emitter and loop all preserve. The audit
   checks that property in the live composition, not just at entry.

`proposition_9_2_of_virtual_input` has only two named implementation
premises: deterministic logspace transducer composition, and
logspace-recognizer preimages under a deterministic logspace
transduction. The independent DFA-emptiness hardness premise is
no longer needed: checkpoint 248 derives it by applying this
nonacceptance compiler and the verified positive-typing recognizer,
using the two simulation closures. Do not report unconditional
completion yet.

Verification: warning-as-error standalone Lake build; concrete
empty-input instantiation of the exact blank-to-footer writer,
protected-register check and eight named axiom audits (no
sorryAx); all 211 frozen hashes. The physical record regressions
were rerun after relocating the configuration count. No manuscript
changes.

Next one architectural step: build one physical virtual-input feeder
that reruns a total deterministic writer to recover either the length
or the bit at the downstream input cursor. Use the polynomial bound
on successful deterministic executions (finite bounded configurations)
to bound the ordinal and counters. Prove the end-marker cases, reset
and all-prefix protected-workspace invariant. Instantiate with
nondeterministic downstream recognition for preimages and with
deterministic write-only downstream output for composition. Apply
`proposition_9_2_of_virtual_input`, then audit the full exact context
and close the task. The two instantiated simulations, rather than a
new inductive-counting machine, are the remaining target.
