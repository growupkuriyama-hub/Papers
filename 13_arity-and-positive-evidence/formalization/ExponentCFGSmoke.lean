import P13.BooleanExponentCFG

open P11.FixedTyping P13.BooleanComparison

private def blocks (_ : Fin 2) : PosWord Bool :=
  ⟨FreeMonoid.of true,by
    intro h
    have h' := congrArg FreeMonoid.length h
    simp at h'⟩

-- The same literal has two distinct block-completion reports.
example : (nextEdges blocks (.boundary 0)).map (fun e => e.1) =
    [(true,some 0),(true,some 1)] := by native_decide
example : (nextEdges blocks (.boundary 1)).map (fun e => e.1) =
    [(true,some 1)] := by native_decide
example : (exponentWord blocks (fun j => if j=0 then 1 else 0)).toList = [true] := by native_decide
example : (exponentWord blocks (fun j => if j=1 then 1 else 0)).toList = [true] := by native_decide

#check P13.MCFG.ErasedPath.decorated_rule
#check P13.MCFG.ErasedPath.lift_derivation
#check P13.MCFG.Materialized.table_exact
#check P13.BooleanComparison.block_tree_indices
#check P13.BooleanComparison.exponent_cfg_exact
