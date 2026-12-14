# Checkpoint 200: linked raw source shape

The blank-start source loader now calls real register arithmetic in
the same physical run. For every four-delimited bit string it returns
the parsed state count, alphabet, cell width and start, the transition
stride and both payload lengths, and its input head at the first
separator next to the payload. The first-exit and whole-prefix tape
bound are preserved. All untouched register values remain as allocated.

The arithmetic fits even when the raw fields are malformed: each
unary field is bounded by the input length. The smoke case has width
zero and a start above the state count. It exercises a real first
exit with the computed payload shape, not acceptance of those data.

Next compare the full length with the literal payload length, then
check the start, alphabet, canonical width and transition-cell range.
No manuscript or PDF changes.
