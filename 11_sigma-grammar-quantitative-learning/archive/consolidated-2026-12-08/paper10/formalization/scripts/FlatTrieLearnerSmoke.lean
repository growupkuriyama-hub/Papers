import P10.FlatTrieLearner
open P10.Reconstruction

def flatUnarySample : FlatForest 4 := #v[
  ⟨0,[],some (1,0)⟩, ⟨2,[0],none⟩,
  ⟨1,[],some (3,0)⟩, ⟨2,[2],none⟩
]

def learnerSmoke := runFlatLearner flatUnarySample (fun _ _ => 0) 1 4

#guard learnerSmoke.rules.length == 4
#guard learnerSmoke.classOfOccurrence[0]? == learnerSmoke.classOfOccurrence[2]?
#guard learnerSmoke.classOfOccurrence[1]? == learnerSmoke.classOfOccurrence[3]?
#guard learnerSmoke.classOfOccurrence[0]? != learnerSmoke.classOfOccurrence[1]?

def typedLearnerSmoke := runFlatLearner flatUnarySample (fun f _ => f) 1 4
#guard typedLearnerSmoke.classOfOccurrence[0]? != typedLearnerSmoke.classOfOccurrence[2]?
#guard typedLearnerSmoke.classOfOccurrence[1]? == typedLearnerSmoke.classOfOccurrence[3]?

def flatEmpty : FlatForest 0 := #v[]
#guard (runFlatLearner flatEmpty (fun _ _ => 0) 0 0).rules.isEmpty
#guard (runFlatLearner flatEmpty (fun _ _ => 0) 0 0).wordWork == 0
