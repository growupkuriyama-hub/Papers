import P13.CappedRowAlignment

open P13.MCFG P13.MCFG.CappedRowAlignment

private def ar : Fin 1 → Nat := fun _ => 1
private def v : Var ar := ⟨0,⟨0,by decide⟩⟩
example : core ([.inl 1, .inl 2, .inr v, .inl 3, .inl 4] : List (Symbol Nat ar)) =
    [.inl 1,.inr v,.inl 4] := rfl
example : core ([.inl 1, .inl 2] : List (Symbol Nat ar)) = [.inl 1] := rfl

#print axioms P13.MCFG.CappedRowAlignment.adapted_literal_row
#print axioms P13.MCFG.CappedRowAlignment.core_ordered
#print axioms P13.MCFG.CappedRowAlignment.core_singleton_blocks
