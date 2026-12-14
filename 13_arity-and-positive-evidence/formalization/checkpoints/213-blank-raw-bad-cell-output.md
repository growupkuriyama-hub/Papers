# Checkpoint 213: out-of-range raw transition outputs the negative table

The actual blank-start shape loader now has a writer continuation
which seeds a physical transition sweep, rewinds the input, enters
the first transition bit, and routes an out-of-range cell to the
fixed negative table. The proof does not read final flags as
transitions. For a parsed and correctly shaped source with nonempty
alphabet and canonical width, an illegal cell gives a bounded
accepting output trace whose word is unique over all accepting traces.

The test has one state and one letter, a true out-of-range transition
bit, and a true legal final flag. This completes the individual
blank-start malformed **numeric** routes. They still need to be
serialized into the same fixed writer, with missing-separator
failure routed rather than merely rejected. No manuscript changes.
