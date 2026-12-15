import P13.CappedRuleReplay

open P13.MCFG.CappedRowAlignment P13.MCFG.CappedUnaryAdapter

private def b (j : Fin 2) : List Nat × List Nat :=
  if j = 0 then ([1,2],[3]) else ([],[4])
example : editList b [0,1] =
    [prefixAt 0 2, prefixAt 0 1, suffixAt 0 3, suffixAt 1 4] := rfl

#print axioms P13.MCFG.CappedRowAlignment.replay_selected
#print axioms P13.MCFG.CappedRowAlignment.child_replay
#print axioms P13.MCFG.CappedRowAlignment.finite_rule_replay
