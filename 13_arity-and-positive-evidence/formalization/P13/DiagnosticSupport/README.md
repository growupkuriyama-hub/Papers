# Finite diagnostic proof dependencies

These 33 files were read from the frozen Paper 11 source revision
ef42b56f26a6a8d0a241cf566a6f59e668863e56 under
11_sigma-grammar-quantitative-learning/formalization/P11/.
The dependency closure is rooted at TransitionLinearDecision,
TransitionTwoWayReductions, CayleyTableDecision and CayleyFibreCertificate.
The already-vendored 211 files in formalization/P11 were compared byte
for byte against this source and not changed. The files here use the
original public namespace so the proofs remain identical; only imports
of another file copied here use the new P13.DiagnosticSupport path.
Original SHA-256 hashes are in original.sha256. Standard Mathlib imports
are unchanged. No fixed-tape general NL=coNL development was imported.

These are local Paper 13 dependencies. This does not change or resume
the other paper's verification.
