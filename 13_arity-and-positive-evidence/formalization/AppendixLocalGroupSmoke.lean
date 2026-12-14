import P13.AppendixHeavyBound

open P11.FixedTyping P13.AppendixSliding P13.AppendixHeavy

local instance : Semigroup Bool := P13.AppendixBinary.orSemigroup

example : ContainsUOne Bool := ⟨MulHom.id Bool,fun _ _ h => h⟩
example : ∃ e f : Bool,e*e=e ∧ ProperBelow e f :=
  containsUOne_iff.mp ⟨MulHom.id Bool,fun _ _ h => h⟩

example : countSites ([.site [0,1] [],.text [2],.site [3] []] : List (Token Nat))=2 := by decide
example : oldTokens ([.site [0,1] [],.text [2],.site [3] []] : List (Token Nat))=[0,1,2,3] := by decide

#check P13.AppendixRees.Intrinsic.rees
#check P13.AppendixRees.Intrinsic.maximal_corner_carrier
#check four_local_group_criteria
#check determined_at_card
#check marked_antichain_bound
