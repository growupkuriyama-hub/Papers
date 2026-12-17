import P10.LearnerTrieTrace
open P10.Reconstruction

-- Empty, strict prefix, repeated key, and same bits with different lengths.
#guard (KeyInterner.initial.batch 3 [[], [0], [0,0], [], [0], [1], [0,0]]).ids ==
  [0,1,2,0,1,3,2]
#guard (packWords 3 [1,3,2]).length == 9
