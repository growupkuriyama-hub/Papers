import P13.AppendixSlidingTyping
import P13.AppendixSlidingImage

open P13.AppendixSliding

example : windows 2 ([0,1,2,3,4] : List Nat) =
    [[0,1,2],[1,2,3],[2,3,4]] := by decide
example : boundary 2 ([0,1,2] : List Nat) [3,4,5] =
    [[1,2,3],[2,3,4]] := by decide
example : boundary 2 ([0] : List Nat) [1,2,3] =
    [[0,1,2]] := by decide
example : windows 2 ([0,1] : List Nat) = [] := by decide
example : windowCode 2 ([0,1,2] : List Nat) = .inl [0,1,2] := by decide
example : windowCode 2 ([0,1,2,3] : List Nat) = .inr ([0,1],[2,3]) := by decide

#check windows_indexed
#check windows_append
#check gamma_long_append
#check signature_append_congr
#check Image.fullMap
#check Image.fullMap_onto
#check P13.AppendixRees.coordinates_formula
#check P13.AppendixIdeal.long_product_enters
#check positiveValue_enters
#check values_congr_of_coordinates
