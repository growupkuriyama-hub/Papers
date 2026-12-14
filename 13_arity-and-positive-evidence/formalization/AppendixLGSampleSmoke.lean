import P13.AppendixLGSample
import P13.IntervalMergeNumbering

open P13.AppendixLG P13.IntervalMerge

example : widths [false,true,false,false] = [2,3] := by decide
example : project [2,1,2] ([1,2,3,4,5] : List Nat) = [[1,2],[3],[4,5]] := by decide

example : numberRows (fun _ : Nat => 0)
    (mergeRows [1,1] ([[.inr (0,0),.inr (0,1)],[.inr (0,2)]] : List (List (Atom Nat Nat Nat)))) =
      [[.inr (0,0)],[.inr (0,1)]] := by decide
example : numberRows (fun _ : Nat => 0)
    (mergeRows [2] ([[.inr (0,0),.inr (0,1)],[.inr (0,2)]] : List (List (Atom Nat Nat Nat)))) =
      [[.inr (0,0)]] := by decide

#check normalized_typed_counts
#check lg_designated_data
#check lg_quadratic_evidence
#check cuts_card
#check interval_cover
