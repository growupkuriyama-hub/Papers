import P13.CappedRowBuffers

open P13.MCFG P13.MCFG.CappedRowAlignment
private def ar : Fin 1 → Nat := fun _ => 1
private def v : Var ar := ⟨0,⟨0,by decide⟩⟩
example : buffers (FreeMonoid.ofList [1,2]) [(v,FreeMonoid.ofList [3,4])] =
    [(v,[2],[3])] := rfl
example : buffers (FreeMonoid.ofList [1,2]) ([] : List (Var ar × FreeMonoid Nat)) =
    [] := rfl
#print axioms P13.MCFG.CappedRowAlignment.buffer_slots
#print axioms P13.MCFG.CappedRowAlignment.core_with_child_buffers
