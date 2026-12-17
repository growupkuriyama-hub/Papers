# Physical 16-column survey registers and exact walk setup

Only Paper 11 formalization files change.

`SurveyTape` has eight odd-lane caller registers and an independent eight-column even walk bank. Its real setup driver copies the source, depth and selected ordinal into the even current-vertex, fuel and target registers. `setup_prepares_walk` returns a well-formed even bank and preserves every odd register, with the original first-payload cursor and one all-prefix workspace bound. The setup is metered. The ordinal countdown detects zero exactly, decrements by exactly one otherwise, and the success total can be incremented with the explicit no-overflow check. A binary regression executes the setup and checks the entire resulting bank.

Next: the claim command can use this exact setup then the framed returning walk, with no changes to the odd data. Then implement skip/claim, count increment on successful return, the final target-match flag and the round's adjacency test. This checkpoint is setup and local guards, not a complete survey or independent NL = coNL proof.
