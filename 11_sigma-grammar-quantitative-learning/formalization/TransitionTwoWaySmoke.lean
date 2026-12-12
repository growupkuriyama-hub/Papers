import P11.TransitionTwoWayReductions

namespace P11.FixedTyping.LabelledGraph.TwoWaySmoke

open Relation Stream.Config DagReduction.Table

private def E (i j : Fin 2) : Bool := decide (i=0 ∧ j=1)

example : countRead (query E) 4 0 0 = 1 := by native_decide
example : selectRead (query E) 4 0 0 = some (0,1) := by native_decide
example : selectRead (query E) 4 0 1 = none := by native_decide
example : emitMatrixAt E 0 1 0 = 1 := by native_decide

private def d (p : Fin 2) (a : Fin 3) : Fin 2 := if a=2 then 0 else p

example : ordinalEdge d (firstIndex 2 3 3) (lastIndex 2 3 3) = false := by native_decide

-- Failure yields a path in the emitted graph, not just in the
-- unencoded abstract configuration predicate.
example : ReflTransGen (fun i j : Fin (vertexWidth 2 3 3) => ordinalEdge d i j = true)
    (firstIndex 2 3 3) (lastIndex 2 3 3) := by
  classical
  have fail : ¬ TableCondition d := by
    intro hf
    obtain ⟨K⟩ := generated_ideal_exists d (by decide)
    have bad := (Generated.failure_iff_branch d K).mpr (by
      refine ⟨(0,1),⟨by decide,0,[2],rfl⟩,0,1,by decide,⟨[],rfl⟩,⟨[],rfl⟩⟩)
    exact bad (hf K)
  by_contra h
  exact fail ((table_to_dag d (by decide) (by decide)).2.mpr h)

end P11.FixedTyping.LabelledGraph.TwoWaySmoke
