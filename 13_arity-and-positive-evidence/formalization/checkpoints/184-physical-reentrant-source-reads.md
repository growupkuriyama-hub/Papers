# Checkpoint 184: return native source-DFA reads to the payload caller

Source `86e202a2`. No manuscript changes.

- A marker-to-marker physical bank phase can now be invoked at the
  first data cell and returns to that cell without changing the
  input head. Both pointer moves and switches are included in its
  exact bounded trajectory.
- The final-state query reads the literal source flag, publishes its
  value in a bank register and returns both heads to the common
  caller, including a real input rewind.
- The transition call initializes its four work columns (including a
  reused accumulator), reads the literal source cell and rewinds
  the input head. Both contracts preserve the documented caller
  fields and return through actual first exits.

The scoped regression checks the two flag codes and whether the
transition setup resets the result while protecting the supplied state.
Next: link guards, actual reads, packing, and bit emission.
