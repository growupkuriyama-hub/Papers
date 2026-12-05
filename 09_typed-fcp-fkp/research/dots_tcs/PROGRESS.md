# Progress

R3-RESET-LAG CHECKED-LOCAL and CHECKED-FINITE. Found an exact Algorithm 1 counterexample to the per-stage consistency assertion used in the wording of KY2017 Theorem 3: L={a,aaa}, inputs a then aaa. The unchanged algorithm can lack a strict order-independent correctness witness even for finite rank-one strong singleton-context languages. Eventual identification is repaired by the next-round guard, not invalidated.

Previous HEAD: `658a67ff2a2bf34f4b2c6424da297206ad31f90f`. English TeX/PDF unchanged.

Next: Check witness nonvacuity specifically for F_n and use a one-step-grace robust witness to guarantee finite upper bounds without touching Algorithm 1. Independently verify the counterexample and characterize robust completeness separately from soundness.
