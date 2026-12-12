import P11.TransitionConfigurationDAG

namespace P11.FixedTyping.LabelledGraph.DagReduction.Table.Smoke
open Relation

private def edges : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)

example : cell edges 0 1 0 0 = 1 := by native_decide
example : cell edges 0 1 1 1 = 3 := by native_decide
example : cell edges 0 1 2 2 = 0 := by native_decide
example : cell edges 0 1 3 3 = 3 := by native_decide
example : emitAt edges 0 1 0 = 1 := by native_decide

private theorem mono {u v : Fin 2} (h : TransGen (Graph edges) u v) : u.val < v.val := by
  have h' {u v : Fin 2} : Graph edges u v → u.val < v.val := by
    rintro ⟨j,hj⟩
    change (0,1) = (u,v) at hj
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
    decide
  induction h with
  | single h => exact h' h
  | tail _ h ih => exact ih.trans (h' h)

example (K : MinimalIdeal (Generated (cell edges 0 1))) :
    ¬ FibreCondition K (Generated.typing (cell edges 0 1)) :=
  (failure_iff_dag_reach edges
    (fun _ _ _ => Subsingleton.elim _ _) 0 1
    (fun _ h => (Nat.lt_irrefl _) (mono h)) K).mpr (.single ⟨0,rfl⟩)

end P11.FixedTyping.LabelledGraph.DagReduction.Table.Smoke
