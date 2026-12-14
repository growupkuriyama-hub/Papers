import P13.DiagnosticSupport.TransitionDagMatrix

/-! Select an edge record of a matrix by re-running its scan. Neither
the selected list nor the output transition table needs storage. -/
namespace P11.FixedTyping.LabelledGraph.DagReduction.Table

variable {X : Type*}

def selectRead (readCell : ℕ → Option X) : ℕ → ℕ → ℕ → Option X
  | 0, _, _ => none
  | fuel+1, i, j =>
    match readCell i with
    | none => selectRead readCell fuel (i+1) j
    | some x => if j=0 then some x else selectRead readCell fuel (i+1) (j-1)

def countRead (readCell : ℕ → Option X) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    countRead readCell fuel (i+1) (acc + (if (readCell i).isSome then 1 else 0))

theorem selectRead_spec (f : ℕ → Option X) (k i j : ℕ) :
    selectRead f k i j = ((List.range' i k).filterMap f)[j]? := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    cases h : f i with
    | none => simp only [selectRead,List.range'_succ,List.filterMap_cons_none,h,ih]
    | some x =>
      cases j <;> simp [selectRead,List.range'_succ,h,ih]

theorem countRead_spec (f : ℕ → Option X) (k i acc : ℕ) :
    countRead f k i acc = acc + ((List.range' i k).filterMap f).length := by
  induction k generalizing i acc with
  | zero => simp [countRead]
  | succ k ih =>
    cases h : f i <;>
      simp [countRead,List.range'_succ,h,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

variable {n : ℕ}

def query (e : Fin n → Fin n → Bool) (i : ℕ) : Option (Fin n × Fin n) :=
  if h : i<n*n then
    let p : Fin n × Fin n := finProdFinEquiv.symm ⟨i,h⟩
    if e p.1 p.2 then some p else none
  else none

theorem query_fin (e : Fin n → Fin n → Bool) (i : Fin (n*n)) :
    query e i.val = (if e (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      then some (finProdFinEquiv.symm i) else none) := by simp [query,i.isLt]

theorem query_edges (e : Fin n → Fin n → Bool) :
    ((List.range' 0 (n*n)).filterMap (query e)) = edgeList e := by
  rw [← List.range_eq_range',← List.map_coe_finRange,List.filterMap_map]
  unfold edgeList allPairs
  have H (W : List (Fin (n*n))) :
      W.filterMap (query e ∘ Fin.val) =
        (W.map finProdFinEquiv.symm).filter (fun p => e p.1 p.2) := by
    induction W with
    | nil => rfl
    | cons a W ih =>
      have hq : (query e ∘ Fin.val) a =
          if e (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
            then some (finProdFinEquiv.symm a) else none := query_fin e a
      by_cases hg : e (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 = true
      · simp only [List.filterMap_cons,hq,hg,if_true,ih,List.map_cons,List.filter_cons]
      · simp only [List.filterMap_cons,hq,hg,if_false,ih,List.map_cons,List.filter_cons,
          Bool.false_eq_true]
  exact H _

theorem count_matrix (e : Fin n → Fin n → Bool) :
    countRead (query e) (n*n) 0 0 = (edgeList e).length := by
  rw [countRead_spec,query_edges,Nat.zero_add]

theorem select_matrix (e : Fin n → Fin n → Bool) (j : Fin (edgeList e).length) :
    selectRead (query e) (n*n) 0 j.val = some (edgesOf e j) := by
  rw [selectRead_spec,query_edges,List.getElem?_eq_getElem j.isLt]
  rfl

def streamEdges (e : Fin n → Fin n → Bool) (s : Fin n)
    (j : Fin (edgeList e).length) : Fin n × Fin n :=
  (selectRead (query e) (n*n) 0 j.val).getD (s,s)

theorem streamEdges_eq (e : Fin n → Fin n → Bool) (s : Fin n) :
    streamEdges e s = edgesOf e := by
  funext j
  simp only [streamEdges,select_matrix,Option.getD_some]

/-- The header count, matrix scans and ordinal cell emitter can be
composed without retaining either of the two intermediate tables. -/
def emitMatrixAt (e : Fin n → Fin n → Bool) (s t : Fin n)
    (offset : Fin ((n+2)*(countRead (query e) (n*n) 0 0+3))) : Fin (n+2) :=
  emitAt (streamEdges e s) s t (Fin.cast (by rw [count_matrix]) offset)

theorem emitMatrixAt_cell (e : Fin n → Fin n → Bool) (s t : Fin n)
    (i : Fin (n+2)) (j : Fin ((edgeList e).length+3)) :
    emitMatrixAt e s t (Fin.cast (by rw [count_matrix]) (finProdFinEquiv (i,j))) =
      cell (edgesOf e) s t i j := by
  unfold emitMatrixAt
  rw [streamEdges_eq]
  exact (congrArg (emitAt (edgesOf e) s t) (Fin.ext rfl)).trans (emit_cell (edgesOf e) s t i j)

/-- The scan adds three ordinal counters: current cell, accepted count,
and the requested record among accepted cells. Bound the composed
workspace as an actual power of two, not only a polynomial schematic. -/
abbrev MatrixEmitterRegisters (n m : ℕ) := EmitterRegisters n m × (Fin 3 → Fin (n*n+1))

theorem matrix_emit_bits (e : Fin n → Fin n → Bool) {b : ℕ} (h : n+2 ≤ 2^b) :
    Fintype.card (MatrixEmitterRegisters n (edgeList e).length) ≤ 2^(26*b+3) := by
  have hsmall : n*n+1 ≤ (n+2)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  have hn : n*n+1 ≤ 2^(2*b) := by
    refine hsmall.trans ((Nat.pow_le_pow_left h 2).trans_eq ?_)
    rw [← pow_mul,Nat.mul_comm b 2]
  rw [show Fintype.card (MatrixEmitterRegisters n (edgeList e).length) =
      Fintype.card (EmitterRegisters n (edgeList e).length) *
        Fintype.card (Fin 3 → Fin (n*n+1)) from Fintype.card_prod _ _]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  calc
    _ ≤ 2^(20*b+3)*(2^(2*b))^3 :=
      Nat.mul_le_mul (edgeList_emitted_bits e h) (Nat.pow_le_pow_left hn 3)
    _ = _ := by
      have he : 20*b+3+2*b*3 = 26*b+3 := by omega
      rw [← pow_mul,←pow_add,he]

end P11.FixedTyping.LabelledGraph.DagReduction.Table
