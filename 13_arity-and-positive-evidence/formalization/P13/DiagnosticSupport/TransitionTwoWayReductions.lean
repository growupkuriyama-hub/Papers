import P13.DiagnosticSupport.TransitionDagMatrixStream

/-! The paper-local complexity interface. Explicit finite tables and
Boolean DAG matrices are mutually reducible in the nonreachability
polarity. The usual external complexity theorem about the DAG
nonreachability language is separate from these checked reductions. -/
namespace P11.FixedTyping.LabelledGraph

open Relation
open Stream.Config
open DagReduction.Table

variable {n m : ℕ}

/-- A table property without an ideal (or a generated-semigroup table)
supplied in its input. The ideal is needed only in the semantics. -/
def TableCondition (d : Fin n → Fin m → Fin n) : Prop :=
  ∀ K : MinimalIdeal (Generated d), FibreCondition K (Generated.typing d)

theorem tableCondition_iff (d : Fin n → Fin m → Fin n) (K : MinimalIdeal (Generated d)) :
    TableCondition d ↔ FibreCondition K (Generated.typing d) := by
  refine ⟨fun h => h K,fun h J => ?_⟩
  have he : K.carrier = J.carrier := Set.Subset.antisymm
    (K.least J.carrier J.nonempty J.mul_mem_left J.mul_mem_right)
    (J.least K.carrier K.nonempty K.mul_mem_left K.mul_mem_right)
  simpa only [FibreCondition,he] using h

theorem generated_ideal_exists (d : Fin n → Fin m → Fin n) (hm : 0 < m) :
    Nonempty (MinimalIdeal (Generated d)) := by
  letI : Nonempty (Generated d) := ⟨Generated.typing d (letter (⟨0,hm⟩ : Fin m))⟩
  exact MinimalIdeal.exists_of_finite

theorem table_to_dag (d : Fin n → Fin m → Fin n) (hn : 0 < n) (hm : 0 < m) :
    (∀ i : Fin (vertexWidth n m (n^2-1)),
      ¬ TransGen (fun j k => ordinalEdge d j k = true) i i) ∧
    (TableCondition d ↔
      ¬ ReflTransGen (fun i j : Fin (vertexWidth n m (n^2-1)) => ordinalEdge d i j = true)
        (firstIndex n m (n^2-1)) (lastIndex n m (n^2-1))) := by
  obtain ⟨K⟩ := generated_ideal_exists d hm
  obtain ⟨ha,he⟩ := ordinal_reduces d hn K
  exact ⟨ha,(tableCondition_iff d K).trans he⟩

theorem dag_to_table (e : Fin n → Fin n → Bool) (s t : Fin n)
    (acyclic : ∀ x, ¬ TransGen (fun p q => e p q=true) x x) :
    (¬ ReflTransGen (fun p q => e p q=true) s t) ↔
      TableCondition (cell (edgesOf e) s t) := by
  obtain ⟨K⟩ := generated_ideal_exists (cell (edgesOf e) s t) (by omega)
  exact (matrix_nonreach_iff_condition e s t acyclic K).trans (tableCondition_iff _ K).symm

end P11.FixedTyping.LabelledGraph
