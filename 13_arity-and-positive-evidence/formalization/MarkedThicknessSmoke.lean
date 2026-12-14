import P13.OneSidedComputedThickness
import P13.MeteredWeightTable

open P13.WeightedDerivation

private def rs : List (Rule (Fin 4)) :=
  [⟨0,[],2⟩,⟨1,[0,0],1⟩,⟨2,[2],0⟩,⟨3,[1],0⟩,⟨3,[],12⟩]

-- Duplicated use of a child is charged twice (1+2+2).
example : (solve rs.toFinset 4).get 1 = liftCost 5 := by native_decide

-- The unsupported zero-cost cycle has infinite cost.
example : (solve rs.toFinset 4).get 2 = ⊤ := by native_decide

-- A one-level branch costs 12; the three-level branch is cheaper.
example : (solve rs.toFinset 1).get 3 = liftCost 12 := by native_decide
example : (solve rs.toFinset 4).get 3 = liftCost 5 := by native_decide
example : (Meter.run rs 4).value.get 3=liftCost 5 := by native_decide

#check P13.WeightedDerivation.solve_complete
#check P13.MCFG.MarkedThickness.thickness_iff
#check P13.MCFG.MarkedThickness.finite_cell_bits
#check P13.Comparison.computed_inclusion_correct
