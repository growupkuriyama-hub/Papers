import P13.CompletionMarkedSlots

open P13 P13.Completion P11.FixedTyping

private def a : PosWord Char := ⟨FreeMonoid.ofList ['a','b'],
  fun h => List.cons_ne_nil 'a' ['b'] (FreeMonoid.ofList.injective h)⟩

private def pieces : List (MarkedSegment Char Bool) :=
  [.slot {true} [.run a 1,.fixed (FreeMonoid.of 'x')],
   .literal '#',.slot {false} [.fixed (FreeMonoid.of 'c')]]

example : (markedWord pieces).toList="abababababababx#c".toList := by decide
example : totalMarks pieces=13 := by decide
example : (pieces.flatMap MarkedSegment.pieces).map Prod.fst=[true,false,true,true,true,true] := by decide
example : ((pieces.flatMap MarkedSegment.pieces).map fun p => p.2.length)=[8,4,2,1,1,1] := by decide
example : expandedWord (pieces.flatMap MarkedSegment.pieces)=markedWord pieces :=
  expand_marked_word _
