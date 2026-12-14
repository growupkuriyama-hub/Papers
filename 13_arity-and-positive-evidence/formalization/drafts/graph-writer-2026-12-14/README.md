# Unchecked draft: graph-to-DFA physical streaming writer

Do not merge this branch as a verification result. Its base is
checkpoint 232 (PR #720), which checks the prepared physical bit
and exact canonical output specification. The two text copies here
are intentionally not imported by Lake.

To resume, restore the two files to `P13/PhysicalCounting/` without
the `.txt` suffix and build `P13.PhysicalCounting.ReachabilityGraphWriter`.
Current barrier: Lean 4.19 reports kernel deep recursion verifying
`graph_payload_cycle_first` and `graph_payload_loop_suffix`; a
direct silent-writer link, named program arguments, and larger
elaborator recursion settings did not fix it. The full writer
file is unvalidated, even though its component calls exist.

Next: prove a small *parametric* cycle contract first, keeping the
writer control counts and stop functions abstract at the kernel
interface; specialize it to the checked per-bit call and the
increment and guard calls in separate statements. Then finish
the prepared loop, join the exact unary footer, and link the
actual blank loader and deterministic space/output bound. Only
afterwards treat DFA emptiness completeness and the general
NL=coNL composition; neither follows from this draft alone.
