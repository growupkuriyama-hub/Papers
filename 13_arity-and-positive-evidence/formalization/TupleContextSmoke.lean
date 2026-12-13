import P13.TupleContext

open P13 P11.FixedTyping

private def letter (n : Nat) : PosWord Nat :=
  ⟨FreeMonoid.ofList [n], by intro h; exact List.cons_ne_nil n [] (FreeMonoid.ofList.injective h)⟩

private def ctx : TupleContext Nat 3 :=
  ⟨FreeMonoid.ofList [7], fun i => letter (4+i.val), FreeMonoid.ofList [8]⟩

private def arg : Tuple Nat 3 := fun i => letter i.val

example : (ctx.fill arg).toList = [7,0,4,1,5,2,8] := by decide

example : TupleContext.totalLength arg = 3 := by decide
