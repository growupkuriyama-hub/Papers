# Checkpoint 179: physically pack each selected Fleischer--Jack cell

Source `86e202a2`. No manuscript changes.

- After a job is selected, three fixed physical bank programs set the
  cell column to dead code zero, reset code `1+n*q0`, or advance
  code `1+n*q'+k'`. The rate-limiting arithmetic is a fixed
  multiply/add on the current bank; no output matrix is stored.
- The proof derives all intermediate capacity checks from the final
  capacity check. The exact bit bank has a genuine first exit and
  retains every column except the output and designated scratch.
- The checked register-plan examples use distinct nonzero input and
  output columns and cover all three choices. Standalone build, four
  named axiom checks and all 211 immutable hashes pass.

Still open: compute the branch at runtime, link the source reads and
emit the selected bits, and form the complete blank-start transducer.
