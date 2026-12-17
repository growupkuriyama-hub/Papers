import P10.CertifiedFlatOutput
open P10.Reconstruction

def certifiedSample : FlatForest 4 := #v[
  ⟨0,[],some (1,0)⟩, ⟨2,[0],none⟩,
  ⟨1,[],some (3,0)⟩, ⟨2,[2],none⟩
]

def certifiedSmoke := runCertifiedFlatLearner certifiedSample (fun _ _ => 0) 1 4
def certifiedTypedSmoke := runCertifiedFlatLearner certifiedSample (fun f _ => f) 1 4

#guard certifiedSmoke.starts == [1,1]
#guard certifiedSmoke.classOfOccurrence == [0,1,0,1]
#guard certifiedSmoke.rules.length == 4
#guard certifiedSmoke.rules.map (·.symbol) == [0,2,1,2]
#guard certifiedSmoke.rules.map (·.childClasses) == [[],[0],[],[0]]
#guard certifiedTypedSmoke.classOfOccurrence == [0,1,2,1]
#guard certifiedTypedSmoke.rules.map (·.childClasses) == [[],[0],[],[2]]
#guard (runCertifiedFlatLearner (#v[] : FlatForest 0) (fun _ _ => 0) 0 0).starts.isEmpty
#guard (runCertifiedFlatLearner (#v[] : FlatForest 0) (fun _ _ => 0) 0 0).rules.isEmpty
#guard (runCertifiedFlatLearner (#v[] : FlatForest 0) (fun _ _ => 0) 0 0).wordWork == 0
