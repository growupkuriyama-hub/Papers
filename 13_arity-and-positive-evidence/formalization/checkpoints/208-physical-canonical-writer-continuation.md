# Checkpoint 208: canonical writer from a prepared source bank

The valid-source output code can now start **after** input validation.
On an unchanged canonical input tape it takes any input-head position
and a correctly sized bank retaining the four source fields, zero,
and output ordinal zero. It computes the output dimensions, physically
rewinds the input, then calls the existing matrix and footer emitter.
There is no new blank allocation, raw-header parse or tape wipe.

The accepted output is the exact encoded Fleischer–Jack table, and all
binary prefixes from the supplied bank satisfy the established bound.
A one-state final source smoke test feeds it the bank actually returned
by the blank-start header loader. The remaining work is retaining these
fields through the validation-to-output path and routing all remaining
malformed verdicts. No manuscript or PDF changes.
