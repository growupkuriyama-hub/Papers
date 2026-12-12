import P11.TwoTrackSliceArithmetic

open P11.Complexity.WorkTape.PowerWord

private def check : Bool :=
  (List.range 7).all fun bits =>
    (List.range (bits+1)).all fun drop =>
      (List.range (bits-drop+1)).all fun width =>
        (List.range (2^bits+3)).all fun x =>
          carryPrefix x bits drop width==slice x (bits-drop-width) width

example : check=true := by native_decide
example : carryPrefix 45 6 1 3=3 := by native_decide
example : carryPrefix 45 6 1 3≠5 := by native_decide
