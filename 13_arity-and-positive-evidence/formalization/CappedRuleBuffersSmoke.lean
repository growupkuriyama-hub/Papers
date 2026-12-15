import P13.CappedRuleBuffers

open P13.MCFG P13.MCFG.CappedRowAlignment
private def ar : Fin 1 → Nat := fun _ => 2
private def v : Var ar := ⟨0,⟨0,by decide⟩⟩
private def w : Var ar := ⟨0,⟨1,by decide⟩⟩
example : lookup v ([(v,[0],[1]),(w,[2],[3])] : List (Buffer Nat ar)) = ([0],[1]) := rfl
example : lookup w ([(v,[0],[1]),(w,[2],[3])] : List (Buffer Nat ar)) = ([2],[3]) := rfl
#print axioms P13.MCFG.CappedRowAlignment.buffer_no_conflict
#print axioms P13.MCFG.CappedRowAlignment.core_rule_semantics
