# Checkpoint 190: connect the fixed standard binary source and target

Source `86e202a2`. No manuscript changes.

- The actual source emitter now accepts on a fixed unrestricted
  binary machine. On every canonical input DFA it starts blank,
  writes the exact unique output and has logarithmic space on every
  finite choice sequence. A polynomial witness is extracted from
  the finite configuration bound without changing the deterministic
  output. No supplied work tape, table, bits or oracle is used.
- For a nonempty alphabet the original table works even with a final
  start. Both duplicate resets loop on the live/dead pair and an
  ordinary source letter merges it; there is no need to physically
  create a delayed-state instance. Two one-state cases check the two
  polarities with and without an accepting start.
- `fj_physical_reduction_on_dfa` connects the emitted literal bits
  to the existing exact physical target recognizer: it accepts iff
  the source DFA language is empty. The target's all-raw-input and
  all-branch correctness remains the checkpoint 167 theorem.

Scope: the source theorem concerns canonical DFA encodings (with a
nonempty alphabet for the reduction polarity). It does not claim an
arbitrary-malformed-source totalizer. The standard class-theoretic
NL-completeness of DFA nonemptiness, cited by the manuscript, is
not reproved by this checkpoint.
