import P13.PhysicalCounting.FleischerJackRawSourceFields
import P13.PhysicalCounting.FleischerJackAddressedFinal
import P13.PhysicalCounting.FleischerJackFinalReturn

/-! Explicit graphs have a one-bit row-major adjacency matrix and a
one-bit final vector, followed by four unary fields. The existing
syntax-only header loader and the physical address arithmetic can
be reused before any graph-to-DFA output is written. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def graphPayload {n : ℕ} (e : Fin n→Fin n→Bool) (target : Fin n) : List Bool :=
  List.ofFn (fun k : Fin (n*n) => let (p,a) := finProdFinEquiv.symm k; e p a) ++
    List.ofFn (fun p : Fin n => decide (p=target))

def graphFields {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) : DfaSourceFields :=
  ⟨⟨n,n,1,graphPayload e target⟩,start.val⟩

def encodeGraph {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) : List Bool :=
  encodeSourceFields (graphFields e start target)

theorem encode_graph_layout {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) :
    encodeGraph e start target=graphPayload e target++
      (false::List.replicate n true)++(false::List.replicate n true)++[false,true]++
      (false::List.replicate start.val true) := by
  simp [encodeGraph,encodeSourceFields,graphFields,encode_table_footer_prefix,List.append_assoc]

theorem encode_graph_length {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) :
    (encodeGraph e start target).length=n*n+3*n+start.val+5 := by
  rw [encode_graph_layout]
  simp only [graphPayload,List.length_append,List.length_ofFn,List.length_cons,List.length_replicate,List.length_nil]
  omega

theorem graph_edge_address {n : ℕ} (p a : Fin n) :
    (finProdFinEquiv (p,a)).val=p.val*n+a.val := by
  change a.val+n*p.val=p.val*n+a.val
  ac_rfl

theorem graph_edge_index_lt {n : ℕ} (p a : Fin n) : p.val*n+a.val<n*n :=
  (graph_edge_address p a) ▸ (finProdFinEquiv (p,a)).isLt

def graphRecordPosition {n : ℕ} (mode : DfaRecord) (p a : Fin n) : ℕ :=
  match mode with
  | .transition => p.val*n+a.val
  | .finalFlag => n*n+p.val

def graphRecordBit {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (target p a : Fin n) : Bool :=
  match mode with
  | .transition => e p a
  | .finalFlag => decide (p=target)

theorem graph_record_pos_lt {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target p a : Fin n) :
    graphRecordPosition mode p a<(encodeGraph e start target).length := by
  rw [encode_graph_length]
  cases mode <;> simp only [graphRecordPosition]
  · have hp := p.isLt
    omega
  · have ha := graph_edge_index_lt p a
    omega

theorem graph_record_bit {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target p a : Fin n) :
    let raw := encodeGraph e start target
    let k := graphRecordPosition mode p a
    readInput (listInput raw)
      (⟨k+1,by have h : k<raw.length := graph_record_pos_lt mode e start target p a; omega⟩ : Fin (raw.length+2))
      = .bit (graphRecordBit mode e target p a) := by
  let raw := encodeGraph e start target
  let k := graphRecordPosition mode p a
  have h : k<raw.length := graph_record_pos_lt mode e start target p a
  have hBit : raw[k]?.getD false=graphRecordBit mode e target p a := by
    have hPay : k<(graphPayload e target).length := by
      simp only [graphPayload,List.length_append,List.length_ofFn]
      cases mode <;> simp only [k,graphRecordPosition]
      · have hp := p.isLt; omega
      · exact (graph_edge_index_lt p a).trans_le (Nat.le_add_right _ _)
    obtain ⟨suffix,hCode⟩ : ∃ suffix,raw=graphPayload e target++suffix := by
      refine ⟨(false::List.replicate n true)++(false::List.replicate n true)++[false,true]++
        (false::List.replicate start.val true),?_⟩
      simpa only [List.append_assoc] using encode_graph_layout e start target
    rw [hCode,List.getElem?_append_left hPay,List.getElem?_eq_getElem hPay,Option.getD_some]
    cases mode
    · change (graphPayload e target)[n*n+p.val]'hPay=decide (p=target)
      unfold graphPayload
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn,Nat.add_sub_cancel_left,List.getElem_ofFn]
    · let j := finProdFinEquiv (p,a)
      have hj : j.val=p.val*n+a.val := graph_edge_address p a
      have hJ : j.val<(graphPayload e target).length := by
        simp only [graphPayload,List.length_append,List.length_ofFn]
        exact j.isLt.trans_le (Nat.le_add_right _ _)
      have eJ : (graphPayload e target)[j.val]'hJ=e p a := by
        unfold graphPayload
        rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]
        change (let (u,v) := finProdFinEquiv.symm j; e u v)=e p a
        rw [show finProdFinEquiv.symm j=(p,a) from Equiv.symm_apply_apply _ _]
      simpa only [hj,k,graphRecordPosition,graphRecordBit] using eJ
  change readInput (listInput raw) (⟨k+1,by omega⟩ : Fin (raw.length+2))=_
  simp [readInput,listInput,show k+1≤raw.length by exact Nat.succ_le_of_lt h,hBit]

/-- Load the graph's actual literal dimensions from a blank tape.
The adjacency block has width one regardless of the output width. -/
theorem blank_graph_fields_first {n : ℕ} (e : Fin n→Fin n→Bool) (start target : Fin n) :
    let raw := encodeGraph e start target
    let N := raw.length
    let W := diagnosticRegisterWidth (Length.width N)
    let cap := 128+128*W
    let x := listInput raw
    ∃ (t : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1))
      (p : Fin (virtualControls blankDfaSource)) (j : Fin (N+2)),
      Rows t 128 ws ∧ ws.length=W ∧ t diagnosticOrigin=marker ∧ t cap=marker ∧
      bankNumbers ws initStartState=start.val ∧ bankNumbers ws initW=1 ∧
      bankNumbers ws initM=n ∧ bankNumbers ws initN=n ∧ j.val=n*n+n+1 ∧
      (∀ k,k≠initStartState → k≠initW → k≠initM → k≠initN →
        bankNumbers ws k=if k.val=0 then N else 0) ∧
      FirstExit blankDfaSource x blankDfaSourceExit (TwoTrack.initial blankDfaSource)
        as (bankAt p j diagnosticOrigin t) ∧
      BoundedTrace blankDfaSource x cap (TwoTrack.initial blankDfaSource) as := by
  simpa [encodeGraph,rawSourceInput,graphFields,sepStates,graphPayload,bankNumbers] using
    blank_raw_source_fields_first (graphFields e start target)


def graphAddressPlan (mode : DfaRecord) := bankPlan (dfaReadPlan mode)

def graphAddressReady (mode : DfaRecord) :=
  link (graphAddressPlan mode).source (fixedAdvance 1) (graphAddressPlan mode).exit (fun _ => 0)

def addressedGraphBit (mode : DfaRecord) :=
  link (graphAddressReady mode) (lookup initZero fjReadPosition fjSeekScratch)
    (secondExit (advanceExit (C:=1))) (fun _ => (lookup initZero fjReadPosition fjSeekScratch).initial)

def addressedGraphExit (mode : DfaRecord) :
    Fin (virtualControls (addressedGraphBit mode))→Bool := secondExit lookupExit

set_option maxHeartbeats 2000000 in
/-- Compute the address before seeking the literal bit. Both the
adjacency and final cases have identical physical frame guarantees. -/
theorem addressed_graph_bit_first {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target p a : Fin n) (i : Fin ((encodeGraph e start target).length+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hFit : (encodeGraph e start target).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let raw := encodeGraph e start target
    let x := listInput raw
    let cap := b+1+128*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (zs : List (Row 128)) (j : Fin (raw.length+2)),
      j.val=graphRecordPosition mode p a+1 ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,k≠fjSeekScratch → ¬DfaReadTemp k → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit (addressedGraphBit mode) x (addressedGraphExit mode)
        (bankAt (addressedGraphBit mode).initial i b t) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
          (observed (.bit (graphRecordBit mode e target p a)) j b u))))) ∧
      BoundedTrace (addressedGraphBit mode) x cap (bankAt (addressedGraphBit mode).initial i b t) as := by
  let raw := encodeGraph e start target
  let x := listInput raw
  let cap := b+1+128*ws.length
  let A := graphAddressPlan mode
  let B := lookup initZero fjReadPosition fjSeekScratch
  have hPos : dfaReadPosition mode (bankNumbers ws)=graphRecordPosition mode p a+1 := by
    cases mode <;> simp [dfaReadPosition,graphRecordPosition,hN,hM,hW,hRow,hCol]
  have hLenBit : graphRecordPosition mode p a<raw.length := graph_record_pos_lt mode e start target p a
  have hAddrFits : dfaReadPosition mode (bankNumbers ws)<2^ws.length := by
    rw [hPos]
    exact (Nat.succ_le_of_lt hLenBit).trans_lt hFit
  have hPositive : 0<n := Nat.zero_lt_of_lt p.isLt
  obtain ⟨tA,ys,as,s,hData,hLen,hLA,hRA,hAddr,hKeep,hEA,hBA⟩ :=
    dfa_read_position_first mode x i b t ws hL hRows hR hZ (by rwa [hN])
      (by rw [hW]; decide) hAddrFits
  rw [hPos] at hAddr
  have hZ' := (hKeep initZero (by unfold DfaReadTemp; decide)).trans hZ
  let j : Fin (raw.length+2) := ⟨graphRecordPosition mode p a+1,by omega⟩
  have hj : readInput x j=.bit (graphRecordBit mode e target p a) := graph_record_bit mode e start target p a
  obtain ⟨bs,u,zs,_,hBound,hExit,hZs,hLenZ,hKeepB,hFrame⟩ :=
    lookup_first initZero fjReadPosition fjSeekScratch (by decide) x j i b tA ys hZ' hAddr hLA hData (by rwa [hLen])
  rw [hj] at hExit
  rw [hLen] at hBound
  obtain ⟨hA,hAB⟩ := fixed_advance_replay (C:=1) x i b 1 tA 0 (by decide)
  have hReady := linked_first_exit A.source (fixedAdvance 1) A.exit (advanceExit (C:=1))
    (fun _ => 0) x (0 : Fin 1) hEA hA
  obtain ⟨hReadyB,_⟩ := hEA.chain_bounded A.source (fixedAdvance 1) A.exit
    (fun _ => 0) x (0 : Fin 1) hBA (hAB.mono (show b+1≤cap by dsimp [cap]; omega))
  have hLink : resumeConfig (fun (_ : Fin (virtualControls (graphAddressReady mode))) => B.initial)
      (mapConfig rightPC (advanceAt (Fin.last 1) i (b+1) tA))=lookupStart fjReadPosition i (b+1) tA := rfl
  have hAll := linked_first_exit (graphAddressReady mode) B (secondExit (advanceExit (C:=1))) lookupExit
    (fun _ => B.initial) x (0 : Fin 1) hReady (hLink.symm ▸ hExit)
  obtain ⟨hAllB,_⟩ := hReady.chain_bounded (graphAddressReady mode) B (secondExit (advanceExit (C:=1)))
    (fun _ => B.initial) x (0 : Fin 1) hReadyB (hLink.symm ▸ hBound)
  refine ⟨_,u,zs,j,rfl,hZs,hLenZ.trans hLen,(hFrame b (.inl le_rfl)).trans hLA,?_,?_,hAll,hAllB⟩
  · have he := hFrame (b+1+128*ys.length) (.inr (by omega))
    rw [hLen] at he
    exact he.trans hRA
  · exact fun k hk ht => (congrArg value (hKeepB k hk)).trans (hKeep k ht)


def graphReadEntry (mode : DfaRecord) := markerEntry _ (addressedGraphBit mode)
def graphReadExit (mode : DfaRecord) : Fin (virtualControls (graphReadEntry mode))→Bool :=
  markerEntryExit (addressedGraphExit mode)
def graphObservedBit (mode : DfaRecord) : Fin (virtualControls (graphReadEntry mode))→Bool :=
  secondExit (secondExit (secondExit (secondExit (secondExit (secondExit
    (fun p : Fin 4 => decide (p=2)))))))

theorem graph_observed_pc (mode : DfaRecord) (f : Bool) :
    graphObservedBit mode (rightPC (rightPC (rightPC (rightPC (rightPC (rightPC (TwoTrack.Counter.symbolPC (.bit f))))))))=f := by
  cases f <;> simp [graphObservedBit,secondExit,rightPC,TwoTrack.Counter.symbolPC]

def graphQuery (mode : DfaRecord) := boolQueryCall (graphReadEntry mode) (graphReadExit mode)
  (graphObservedBit mode) initZero fjFinalOne fjFinalColumn

/-- Re-enter the aligned caller and publish the actual bit in its
Boolean register. The output-side ordinals and dimensions are not
changed by either graph lookup. -/
theorem graph_query_first {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target p a : Fin n) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjFinalOne=1)
    (hFit : (encodeGraph e start target).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let raw := encodeGraph e start target
    let x := listInput raw
    let cap := b+1+128*ws.length
    ∃ u out debit, AlignedRun (graphQuery mode) x 0 (b+1) cap debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers out fjFinalColumn=(if graphRecordBit mode e target p a then 1 else 0) ∧
      ∀ k,k≠fjFinalColumn → k≠fjSeekScratch → ¬DfaReadTemp k →
        bankNumbers out k=bankNumbers ws k := by
  let raw := encodeGraph e start target
  let x := listInput raw
  let cap := b+1+128*ws.length
  let f := graphRecordBit mode e target p a
  obtain ⟨as,tA,wA,j,_,hRowsA,hLenA,hLA,hRA,hKeepA,hEA,hBA⟩ :=
    addressed_graph_bit_first mode e start target p a 0 b t ws hN hM hW hRow hCol hZ hFit hL hRows hR
  obtain ⟨hE,hB⟩ := marker_entry_first (addressedGraphBit mode) (addressedGraphExit mode) x 0 b t
    (show b+1≤cap by dsimp [cap]; omega) hEA hBA
  let code : Fin (virtualControls (graphReadEntry mode)) := rightPC (rightPC (rightPC (rightPC (rightPC (rightPC (TwoTrack.Counter.symbolPC (.bit f)))))))
  have hEnter : mapConfig (rightPC (q:=2))
      (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
        (Wide.observed (.bit f) j b tA)))))=alignedAt code j b tA := rfl
  rw [hEnter] at hE
  have hB' : BoundedTrace (graphReadEntry mode) x (b+1+128*wA.length)
      (alignedAt (graphReadEntry mode).initial 0 (b+1) t) ([0,0]++as) := by
    rw [hLenA]
    exact hB
  have hRA' : tA (b+1+128*wA.length)=marker := by rw [hLenA]; exact hRA
  have hZ' : value (column initZero wA)=0 := (hKeepA _ (by decide) (by unfold DfaReadTemp; decide)).trans hZ
  have hOne' : value (column fjFinalOne wA)=1 := (hKeepA _ (by decide) (by unfold DfaReadTemp; decide)).trans hOne
  obtain ⟨u,out,hRun,hRowsU,hLenU,hVal,hKeepU,hLU,hRU⟩ :=
    bool_query_return (graphReadEntry mode) (graphReadExit mode) (graphObservedBit mode)
      initZero fjFinalOne fjFinalColumn x b (([0,0]++as).length) t tA wA code j ([0,0]++as)
      le_rfl hB' hE hZ' hOne' hLA hRowsA hRA'
  rw [hLenA] at hRun hRU
  have he : graphObservedBit mode code=f := graph_observed_pc mode f
  rw [he] at hVal
  exact ⟨u,out,_,hRun,hRowsU,hLenU.trans hLenA,hLU,hRU,hVal,
    fun k hk hs ht => (congrArg value (hKeepU k hk)).trans (hKeepA k hs ht)⟩

end P13.Diagnostics.ReachabilityDFA
