import P13.CappedUnaryAdapter

open P13.MCFG.CappedUnaryAdapter
private def pre : Edit Bool 2 := ⟨0,true,true⟩
private def post : Edit Bool 2 := ⟨1,false,false⟩

example : row pre 0 = [Sum.inl true,Sum.inr (slot 0)] := by decide
example : row pre 1 = [Sum.inr (slot 1)] := by decide
example : row post 1 = [Sum.inr (slot 1),Sum.inl false] := by decide
example : P13.MCFG.letters (row pre 0) + P13.MCFG.letters (row pre 1) = 1 := by decide

#print axioms P13.MCFG.CappedUnaryAdapter.rule
#print axioms P13.MCFG.CappedUnaryAdapter.ordered
#print axioms P13.MCFG.CappedUnaryAdapter.nonAdjacent
#print axioms P13.MCFG.CappedUnaryAdapter.prefix_chain
#print axioms P13.MCFG.CappedUnaryAdapter.suffix_chain
