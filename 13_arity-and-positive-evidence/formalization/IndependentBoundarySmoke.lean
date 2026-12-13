import P13.IndependentTestLowerBound
import P13.IndependentClassGrowth
import P13.GeneralOneHoleCompletion

open P13.Lower

-- The degree-six polynomial with coefficient one hundred is already
-- beaten at depth sixty, consistent with the unbounded-degree theorem.
example : 100*(60 : ℕ)^6<2^60 := by decide
example : rhsRank ([Sum.inl (),Sum.inr false,Sum.inr true,Sum.inl ()] : List (Unit⊕Bool))=2 := by decide

#check @independent_test_lower_family
#check @rankTwo_oneSlot_implies_fibreCondition
#check @P13.Observation.restricted_classes_poly_iff
#check @P13.Observation.restricted_joint_representatives
#check @P13.Completion.general_one_completion_bound
