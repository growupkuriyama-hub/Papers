import P13.CappedRowAdjacency

open P13.MCFG P13.MCFG.CappedRowAlignment
private def ar : Fin 2 → Nat := fun _ => 1
private def v : Var ar := ⟨0,⟨0,by decide⟩⟩
private def w : Var ar := ⟨1,⟨0,by decide⟩⟩
example : adjacent none (core ([.inr v,.inl 1,.inl 2,.inr w] : List (Symbol Nat ar))) = [] := rfl
example : adjacent none (core ([.inr v,.inr w] : List (Symbol Nat ar))) = [(v,w)] := rfl
#print axioms P13.MCFG.CappedRowAlignment.core_adjacent
#print axioms P13.MCFG.CappedRowAlignment.core_nonAdjacent
