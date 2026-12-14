# Checkpoint 215: all parsed sources use one fixed binary writer

One fixed physical binary writer now runs the real length, domain,
canonical width, and transition-only cell checks in order, then
writes exactly the Fleischer–Jack table on canonical input or the
fixed negative table for any parsed numeric error. The success
branch retains the original read-only tape, zero and output ordinal,
and the exact source header throughout. Dedicated scratch columns
are reset before seeding the real transition scan.

The unique accepting output is certified with a common space bound
and its literal target has the reduction's exact polarity on the
entire parsed domain. The regression uses one actual writer for all
five kinds of numeric failure and a canonical source. Missing
separator inputs do not yet enter this parsed writer; that is the
remaining serial branch. No manuscript or PDF changes.
