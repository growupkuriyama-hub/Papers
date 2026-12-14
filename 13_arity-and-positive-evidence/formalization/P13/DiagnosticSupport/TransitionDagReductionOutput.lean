import P13.DiagnosticSupport.TransitionDagTable
import P13.DiagnosticSupport.TransitionGraphRenaming
import Mathlib.Logic.Equiv.Fin.Basic

/-! The hardness reduction at the emitted-table interface. A read-only
edge list is provided by distinct edge indices. The nonreachability
polarity corresponds to satisfaction of the condition. -/
namespace P11.FixedTyping.LabelledGraph.DagReduction.Table

open Relation

variable {n m : ℕ}

/-- The cell table has exactly the alphabet and states of the semantic
hardness construction, up to relabeling. -/
theorem failure_iff_dag_reach (edges : Fin m → Fin n × Fin n)
    (unique : Function.Injective edges) (s t : Fin n)
    (acyclic : ∀ x, ¬ TransGen (Graph edges) x x)
    (K : MinimalIdeal (Generated (cell edges s t))) :
    (¬ FibreCondition K (Generated.typing (cell edges s t))) ↔ ReflTransGen (Graph edges) s t := by
  have hr := exists_branch_rename (stateEquiv (n:=n)) (labelEquiv edges unique)
    (d:=cell edges s t) (e:=delta (E:=Graph edges) s t) (cell_refines edges s t)
  exact ((Generated.failure_iff_branch (cell edges s t) K).trans hr).trans
    (reach_iff_branch s t acyclic).symm

theorem condition_iff_dag_nonreach (edges : Fin m → Fin n × Fin n)
    (unique : Function.Injective edges) (s t : Fin n)
    (acyclic : ∀ x, ¬ TransGen (Graph edges) x x)
    (K : MinimalIdeal (Generated (cell edges s t))) :
    FibreCondition K (Generated.typing (cell edges s t)) ↔ ¬ ReflTransGen (Graph edges) s t := by
  classical
  exact not_not.symm.trans (not_congr (failure_iff_dag_reach edges unique s t acyclic K))

/-- Row-major streamed output: each output index reads at most one edge
record. The complete table need not be held in working memory. -/
def emitAt (edges : Fin m → Fin n × Fin n) (s t : Fin n)
    (offset : Fin ((n+2)*(m+3))) : Fin (n+2) :=
  let rc : Fin (n+2) × Fin (m+3) := finProdFinEquiv.symm offset
  cell edges s t rc.1 rc.2

theorem emit_cell (edges : Fin m → Fin n × Fin n) (s t : Fin n)
    (i : Fin (n+2)) (j : Fin (m+3)) :
    emitAt edges s t (finProdFinEquiv (i,j)) = cell edges s t i j := by
  simp [emitAt]

/-- An explicit read guard: if the column is an edge, its index is
in bounds; changing any other input record cannot change the output.
For a special column, no edge record is needed. -/
theorem emit_read_local (edges edges' : Fin m → Fin n × Fin n) (s t : Fin n)
    (i : Fin (n+2)) (j : Fin (m+3))
    (h : ∀ hj : j.val<m, edges ⟨j.val,hj⟩ = edges' ⟨j.val,hj⟩) :
    cell edges s t i j = cell edges' s t i j := by
  unfold cell
  split
  · rfl
  · split
    · next hj => rw [h hj]
    · rfl

/-- Workspace template for the emitted matrix: stream cursor, row,
column, input edge address, two endpoint cells, source, target, result.
These are bounded words; together they occupy a logarithmic bit budget. -/
abbrev EmitterRegisters (n m : ℕ) :=
  Fin ((n+2)*(m+3)) × (Fin 6 → Fin (n+2)) × (Fin 2 → Fin (m+3)) × Fin 8

theorem emit_registers_bound (n m : ℕ) :
    Fintype.card (EmitterRegisters n m) ≤ 8*(n+m+3)^10 := by
  simp only [EmitterRegisters,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  calc
    _ = 8*(n+2)^7*(m+3)^3 := by ring
    _ ≤ 8*(n+m+3)^7*(n+m+3)^3 := by gcongr <;> omega
    _ = _ := by ring

theorem emit_register_bits (n m b : ℕ) (h : n+m+3 ≤ 2^b) :
    Fintype.card (EmitterRegisters n m) ≤ 2^(10*b+3) := by
  refine (emit_registers_bound n m).trans ?_
  calc
    _ ≤ 8*(2^b)^10 := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm b 10, pow_add]; ring

end P11.FixedTyping.LabelledGraph.DagReduction.Table
