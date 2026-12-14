import P13.GeometryIntervals

open P11.FixedTyping P13

private def positive (l : List Bool) (h : l≠[]) : PosWord Bool :=
  ⟨FreeMonoid.ofList l,fun e => h (congrArg FreeMonoid.toList e)⟩

private def E : TupleContext Bool 2 :=
  ⟨FreeMonoid.ofList [true,false],fun _ => positive [false] (by decide),FreeMonoid.ofList [true]⟩
private def u : Tuple Bool 2 := fun j =>
  if j=0 then positive [true,true] (by decide) else positive [true] (by decide)

#guard E.slotOffset u 0 == 2
#guard E.slotOffset u 1 == 5
#guard (E.fill u).toList == [true,false,true,true,false,true,true]
#guard ((E.fill u).toList.drop (E.slotOffset u 0)).take 2 == [true,true]
#guard ((E.fill u).toList.drop (E.slotOffset u 1)).take 1 == [true]
