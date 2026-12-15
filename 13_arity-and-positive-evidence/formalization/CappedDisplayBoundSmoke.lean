import P13.CappedDisplayBound

open P13.CappedDisplayBound

private def p : List (List Nat × List (Token Nat Bool)) :=
  [([8],[.letter 0,.slot false,.letter 1]),([9],[.letter 2,.slot true,.letter 3])]

private def naming (i : Bool) : List Nat := if i then [4,4] else [5,5]

-- Two components, each with one name and both available literal gaps.
example : (body naming p ++ [[7]]).length = 2*2*1+2*2+1 := rfl
example : displayed naming p [7] = [8,0,5,5,1,9,2,4,4,3,7] := rfl

-- Adjacent literals must be removed by the separate normalization step.
example : ¬ solitary ([.letter 0, .letter 1] : List (Token Nat Bool)) := id

#print axioms P13.CappedDisplayBound.component_bound
#print axioms P13.CappedDisplayBound.body_bound
#print axioms P13.CappedDisplayBound.capped_display
