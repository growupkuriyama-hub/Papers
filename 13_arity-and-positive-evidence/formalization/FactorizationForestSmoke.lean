import P13.ForestRepeatedCuts
import P13.ForestHomogeneous
import P13.ForestJSuffix
import Mathlib.Data.ZMod.Basic

open P13.OneHole.ForestCut
open P13.OneHole.ForestGreen

section
local instance : Fintype (Multiplicative (ZMod 2)) := inferInstanceAs (Fintype (ZMod 2))
example : RamseyanHeight (Multiplicative (ZMod 2)) := group_RamseyanHeight _
end

example : StrictAbove (0 : ℕ) 1 := by
  refine ⟨⟨0,1,by simp⟩,?_⟩
  rintro ⟨x,y,h⟩
  simp at h

example : OrderedTree (fun (_ _ : ℕ) => (1 : ℕ)) 1 0 2 :=
  OrderedTree.binary (j:=1) (by decide) (by decide) (OrderedTree.leaf 0 rfl) (OrderedTree.leaf 0 rfl)

#check @forest_of_palette
#check @graft_tree
#check @homogeneous_forest
#check @sameH_has_idempotent
#check @sameH_cancel_left
#check @exists_cut_class
#check @shortest_J_suffix
#check @decompose_from_root

#check @cut_palette_charge
#check @repeated_colour_middle
