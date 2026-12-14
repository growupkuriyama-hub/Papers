import P13.DiagnosticSupport.TransitionConfigurationOutput
import Mathlib.Data.List.Nodup

/-! The common DAG encoding used for both directions. A Boolean matrix
can be streamed as its distinct true entries in row-major order,
using just a cell counter and an emitted-record counter. -/
namespace P11.FixedTyping.LabelledGraph.DagReduction.Table

open Relation
variable {n : ℕ}

def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange (n*n)).map finProdFinEquiv.symm

theorem allPairs_mem (p : Fin n × Fin n) : p ∈ allPairs n :=
  List.mem_map.mpr ⟨finProdFinEquiv p,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩

theorem allPairs_nodup (n : ℕ) : (allPairs n).Nodup :=
  (List.nodup_finRange (n*n)).map finProdFinEquiv.symm.injective

def edgeList (e : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (allPairs n).filter (fun p => e p.1 p.2)

theorem edgeList_mem (e : Fin n → Fin n → Bool) (x y : Fin n) :
    (x,y) ∈ edgeList e ↔ e x y = true := by
  simp only [edgeList,List.mem_filter,allPairs_mem,true_and]

theorem edgeList_length (e : Fin n → Fin n → Bool) : (edgeList e).length ≤ n*n := by
  refine (List.length_filter_le _ _).trans_eq ?_
  simp [allPairs,List.length_finRange]

def edgesOf (e : Fin n → Fin n → Bool) : Fin (edgeList e).length → Fin n × Fin n :=
  (edgeList e).get

theorem edgesOf_injective (e : Fin n → Fin n → Bool) : Function.Injective (edgesOf e) :=
  List.nodup_iff_injective_get.mp ((allPairs_nodup n).filter _)

theorem graph_edgesOf (e : Fin n → Fin n → Bool) (p q : Fin n) :
    Graph (edgesOf e) p q ↔ e p q=true := by
  rw [← edgeList_mem e p q]
  exact List.mem_iff_get.symm

/-- Both the intermediate edge stream and the final transition table
may be regenerated cellwise. The correctness statement uses the
common Boolean-matrix DAG language. -/
theorem matrix_nonreach_iff_condition (e : Fin n → Fin n → Bool) (s t : Fin n)
    (acyclic : ∀ x, ¬ TransGen (fun p q => e p q=true) x x)
    (K : MinimalIdeal (Generated (cell (edgesOf e) s t))) :
    (¬ ReflTransGen (fun p q => e p q=true) s t) ↔
      FibreCondition K (Generated.typing (cell (edgesOf e) s t)) := by
  have he (x y : Fin n) := graph_edgesOf e x y
  have ha (x : Fin n) : ¬ TransGen (Graph (edgesOf e)) x x :=
    fun h => acyclic x (h.mono (fun p q h' => (he p q).mp h'))
  have hr : ReflTransGen (Graph (edgesOf e)) s t ↔
      ReflTransGen (fun p q => e p q=true) s t :=
    ⟨fun h => h.mono (fun p q h' => (he p q).mp h'),
      fun h => h.mono (fun p q h' => (he p q).mpr h')⟩
  exact (not_congr hr.symm).trans (condition_iff_dag_nonreach _ (edgesOf_injective e) s t ha K).symm

/-- Algebra used to compose the two finite-index emitter budgets when
these reductions are read in the ordinary logspace input model. -/
theorem edgeList_emitted_bits (e : Fin n → Fin n → Bool) {b : ℕ} (h : n+2 ≤ 2^b) :
    Fintype.card (EmitterRegisters n (edgeList e).length) ≤ 2^(20*b+3) := by
  have he := edgeList_length e
  have h' : n+(edgeList e).length+3 ≤ (n+2)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  have hh : n+(edgeList e).length+3 ≤ 2^(2*b) := by
    refine h'.trans ((Nat.pow_le_pow_left h 2).trans_eq ?_)
    rw [← pow_mul, Nat.mul_comm b 2]
  simpa only [← Nat.mul_assoc,show 10*2=20 from rfl] using
    emit_register_bits n (edgeList e).length (2*b) hh

end P11.FixedTyping.LabelledGraph.DagReduction.Table
