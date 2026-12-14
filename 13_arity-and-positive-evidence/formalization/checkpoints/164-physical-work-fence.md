# Checkpoint 164: physical truncation behind a prepared fence

Manuscript source `e6851d8f`; no manuscript changes.

- A generic fixed program simulates any binary guest after a workspace
  fence has been installed. One track carries guest data, and the
  separate fence track cannot be erased by guest writes.
- `fenced_guest_exact` proves equality between arbitrary unrestricted
  physical acceptance of this simulation and the guest's bounded
  acceptance from the starting configuration.
- `fenced_binary_all_prefixes` establishes the space cap on *all*
  physical prefixes, including unaligned microsteps and different
  choices at each microstep. It is not limited to successful runs.
- Actual binary execution controls test immediate fence crossing and
  crossing after a write at the fence; both fail at the short cap
  and succeed with one additional guest cell.

Next: physically install the fence using the diagnostic's already
verified variable-width blank setup, then enter the guest at that
allocator handoff. This checkpoint assumes the fence is present;
it does not yet give unrestricted blank-start space for the diagnostic.
The physical Fleischer–Jack output transducer and whole Proposition
9.2 are still open.
