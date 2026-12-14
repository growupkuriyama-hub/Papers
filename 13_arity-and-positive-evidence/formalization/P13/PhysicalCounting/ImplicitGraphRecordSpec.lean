import P13.PhysicalCounting.ReachabilityGraphQueryFooter
import P13.PackedOrdinalStep
import P13.LogspaceRuntime.WorkTapeStandardConnection

/-! Arithmetic interface for a non-materialized configuration graph:
a record can be answered from the two local ordinals, a layer comparison,
and a single source-input observation. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter

abbrev layerOf {q N k : ℕ} (p : Fin (width q N k)) : Fin (clock q N k+1) :=
  (finProdFinEquiv.symm p).1

abbrev stateOf {q N k : ℕ} (p : Fin (width q N k)) : Fin (size q N k) :=
  (finProdFinEquiv.symm p).2

theorem graph_layer_nat {q N k : ℕ} (p : Fin (width q N k)) :
    (layerOf (q:=q) (N:=N) (k:=k) p).val=p.val/size q N k := rfl

theorem graph_state_nat {q N k : ℕ} (p : Fin (width q N k)) :
    (stateOf (q:=q) (N:=N) (k:=k) p).val=p.val%size q N k := rfl

theorem dag_transition_single_observation {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (p z : Fin (width q N k)) :
    let u := stateOf (q:=q) (N:=N) (k:=k) p
    let v := stateOf (q:=q) (N:=N) (k:=k) z
    let obs := readInput x (inputAddress (packedCodec q N k u))
    graphRecordBit .transition (dagEdge M x) (dagLast q N k) p z =
      (decide (z.val/size q N k=p.val/size q N k+1) &&
        (decide (u=v) || localArc M obs u v)) := by
  dsimp only
  rw [localArc_exact]
  simp only [graphRecordBit,dagEdge,Layered.edgeBit,packedArcBit,packedOrdinalStep_eq,
    graph_layer_nat]

theorem dag_last_rank (q N k : ℕ) :
    (dagLast q N k).val=size q N k*clock q N k := by
  change (last q N k).val+size q N k*clock q N k=_
  have he : last q N k=acceptingRank q N k := by
    rw [←rank_reencode_accepting]
    rfl
  rw [he]
  simp only [acceptingRank,Nat.zero_add]

theorem dag_final_direct_test {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (p z : Fin (width q N k)) :
    graphRecordBit .finalFlag (dagEdge M x) (dagLast q N k) p z =
      decide (p.val=size q N k*clock q N k) := by
  unfold graphRecordBit
  rw [←dag_last_rank]
  simp only [Fin.ext_iff]

theorem bounded_machine_empty_dfa {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool) :
    ¬FleischerJack.accepted (step (dagEdge (k:=k) M x))
      (live (dagFirst M)) (final (dagLast q N k)) ↔ ¬Accepts M x k :=
  not_congr ((accepts_iff_reach (dagEdge M x) (dagFirst M) (dagLast q N k)).trans (dag_reach_iff M x))


/-- The exact polarity in the literal DFA codec. Its existential
meaning cannot be changed by a different parse of the same bit string:
the total deterministic DFA writer has only one successful output. -/
theorem raw_bounded_dfa_emptiness {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool) :
    let e := dagEdge (k:=k) M x
    let s := dagFirst (n:=N) (k:=k) M
    let z := dagLast q N k
    RawEmptyDfa (encodeDfaSource (step e) (live s) (final z)) ↔ ¬Accepts M x k := by
  let e := dagEdge (k:=k) M x
  let s := dagFirst (n:=N) (k:=k) M
  let z := dagLast q N k
  let raw := encodeDfaSource (step e) (live s) (final z)
  obtain ⟨canonical,hGraph⟩ := canonical_graph_output_exact e s z
  obtain ⟨out,total,hRaw⟩ := totalized_dfa_writer_exact raw
  obtain ⟨bs,_,hAccept,hOut⟩ := total.1
  have hUnique := canonical.2 bs hAccept
  rw [hOut] at hUnique
  rw [hUnique] at hRaw
  exact hRaw.symm.trans (hGraph.trans (not_congr (dag_reach_iff M x)))

/-- With a supplied standard-space bound, the same exact statement
applies to the original unbounded-tape program. This is a semantic
bridge, not a logspace compiler for the printed DFA. -/
theorem raw_standard_dfa_emptiness {q c N : ℕ} (M : Program q c) (x : Fin N→Bool)
    (cap : ℕ→ℕ) (space : AcceptingSpace M cap) :
    let k := cap N
    let e := dagEdge (k:=k) M x
    let s := dagFirst (n:=N) (k:=k) M
    let z := dagLast q N k
    RawEmptyDfa (encodeDfaSource (step e) (live s) (final z)) ↔
      ¬Reach (unboundedStep M x) (unboundedStart M) none :=
  (raw_bounded_dfa_emptiness (k:=cap N) M x).trans
    (not_congr (accepts_iff_unbounded_of_bound M x (cap N) (space x)))


theorem clocked_width_square (q N k : ℕ) :
    width q N k=size q N k*size q N k := by
  unfold width clock
  have h : 1≤size q N k := by unfold size; omega
  rw [Nat.sub_add_cancel h]

/-- Every value in the pending bank's graph-output header fits in
a width linear in the number of configuration bits, even though
the number of graph vertices can exceed the length of the raw tape. -/
theorem implicit_graph_header_fit {q N k bits : ℕ}
    (hSize : size q N k≤2^bits) :
    graphDfaWidth (width q N k)<6*bits+4 ∧
      graphDfaBits (width q N k)<2^(6*bits+4) := by
  let v := width q N k
  let b := graphDfaWidth v
  have hv : 0<v := by
    unfold v
    rw [clocked_width_square]
    have h : 0<size q N k := by unfold size; omega
    exact Nat.mul_pos h h
  have hV : v≤2^(bits+bits) := by
    unfold v
    rw [clocked_width_square,pow_add]
    exact Nat.mul_le_mul hSize hSize
  have hP : 0<(2:ℕ)^(bits+bits) := Nat.two_pow_pos _
  have hVp : v+1≤2^(bits+bits+1) := by rw [pow_succ]; omega
  have hB : b≤bits+bits+1 := by
    unfold b
    rw [graph_dfa_width_eq v hv]
    exact TwoTrack.Length.width_min (Nat.lt_of_succ_le hVp)
  have hBW : b≤2^(bits+bits+1) := hB.trans (Nat.lt_two_pow_self).le
  have hCells : graphDfaCells v≤2^(6*bits+2) := by
    change (v+1)*(v*b)≤2^(6*bits+2)
    have h := Nat.mul_le_mul hVp (Nat.mul_le_mul hV hBW)
    rw [←pow_add,←pow_add,show bits+bits+1+(bits+bits+(bits+bits+1))=6*bits+2 by omega] at h
    exact h
  have hVp' : v+1≤2^(6*bits+2) :=
    hVp.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hAdd : graphDfaBits v≤2^(6*bits+3) := by
    unfold graphDfaBits
    rw [show 6*bits+3=6*bits+2+1 by omega,pow_succ]
    omega
  exact ⟨hB.trans_lt (by omega),hAdd.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

theorem implicit_graph_logarithmic_bank (q N slope slack h : ℕ) (hq : q≤2^h) :
    let k := logarithmicCut slope slack N
    let bits := h+inputBits N+2*(slope*inputBits N+(slack+1))+2
    let W := 6*bits+4
    graphDfaWidth (width q N k)<W ∧ graphDfaBits (width q N k)<2^W ∧ N<2^W := by
  let i := inputBits N
  let k := logarithmicCut slope slack N
  let bits := h+i+2*(slope*i+(slack+1))+2
  have hk : k+1≤slope*i+(slack+1) := by simp [k,i,logarithmicCut,Nat.add_assoc]
  have hSize := size_bit_bound q N k i slope (slack+1) h hq (inputBits_covers N) hk
  have hFit := implicit_graph_header_fit hSize
  have hN : N<2^i := (show N<N+2 by omega).trans_le (inputBits_covers N)
  have hLe : i≤6*bits+4 := by unfold bits; omega
  exact ⟨hFit.1,hFit.2,hN.trans_le (Nat.pow_le_pow_right (by decide) hLe)⟩

end P13.Diagnostics.ReachabilityDFA
