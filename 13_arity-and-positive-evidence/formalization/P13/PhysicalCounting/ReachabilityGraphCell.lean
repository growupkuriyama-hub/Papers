import P13.PhysicalCounting.ReachabilityGraphOutputSpec
import P13.PhysicalCounting.SameTapeGuardCall
import P13.PhysicalCounting.FleischerJackEmitBit

/-! A selected graph record determines a full DFA cell. The sink row
does not query the graph. For a live row the aligned physical graph
query chooses a protected numeric source for the result. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def graphFalseSource : DfaRecord→Fin 128
  | .transition => initN
  | .finalFlag => initZero
def graphTrueSource : DfaRecord→Fin 128
  | .transition => fjReadLetter
  | .finalFlag => fjDivOneCol

def graphCellCopy (src : Fin 128) := copyRoutine initZero [(src,fjCellColumn)]
def graphBitGuard : List (RegisterTest 128) := [(fjFinalColumn,initZero,false)]
def graphSinkGuard : List (RegisterTest 128) := [(fjReadState,initN,true)]

def graphChoose (mode : DfaRecord) :=
  conditionalCall initZero graphBitGuard (graphCellCopy (graphTrueSource mode))
    (graphCellCopy (graphFalseSource mode))
def graphCellWith (mode : DfaRecord) (query : AlignedRoutine) :=
  conditionalCall initZero graphSinkGuard (graphCellCopy (graphFalseSource mode))
    (query.thenCall (graphChoose mode))

def graphCell (mode : DfaRecord) := graphCellWith mode (graphQuery mode)

def graphCellResult {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (target : Fin n) (p : Fin (n+1)) (a : Fin n) : ℕ :=
  match mode with
  | .transition => (step e p a).val
  | .finalFlag => if final target p then 1 else 0

def GraphCellStable (k : Fin 128) : Prop :=
  k≠fjCellColumn ∧ k≠fjFinalColumn ∧ k≠fjSeekScratch ∧ ¬DfaReadTemp k

instance (k : Fin 128) : Decidable (GraphCellStable k) := by
  unfold GraphCellStable DfaReadTemp
  infer_instance

def GraphQueryContract {N n : ℕ} (Q : AlignedRoutine) (x : Fin N→Bool)
    (mode : DfaRecord) (e : Fin n→Fin n→Bool) (target : Fin n) : Prop :=
  ∀ (p a : Fin n) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)),
    bankNumbers ws initN=n → bankNumbers ws initM=n → bankNumbers ws initW=1 →
    bankNumbers ws fjReadState=p.val → bankNumbers ws fjReadLetter=a.val →
    bankNumbers ws initZero=0 → bankNumbers ws fjDivOneCol=1 →
    N<2^ws.length → t b=marker → Rows t (b+1) ws → t (b+1+128*ws.length)=marker →
    ∃ u out debit, AlignedRun Q x 0 (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjFinalColumn=(if graphRecordBit mode e target p a then 1 else 0) ∧
      ∀ k, GraphCellStable k → bankNumbers out k=bankNumbers ws k

theorem explicit_graph_query_contract {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target : Fin n) :
    GraphQueryContract (graphQuery mode) (listInput (encodeGraph e start target)) mode e target := by
  intro p a b t ws hN hM hW hRow hCol hZ hOne hFit hL hRows hR
  obtain ⟨u,out,debit,hRun,hData,hLen,hLeft,hRight,hBit,hKeep⟩ :=
    graph_query_first mode e start target p a b t ws hN hM hW hRow hCol hZ hOne hFit hL hRows hR
  exact ⟨u,out,debit,hRun,hData,hLen,hLeft,hRight,hBit,fun k hk => hKeep k hk.2.1 hk.2.2.1 hk.2.2.2⟩


theorem graph_cell_copy_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (src : Fin 128)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun (graphCellCopy src) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=bankNumbers ws src ∧
      ∀ k,k≠fjCellColumn → bankNumbers out k=bankNumbers ws k := by
  obtain ⟨u,hRun,hData,hLeft,hRight⟩ := copy_routine_first initZero [(src,fjCellColumn)] x i b t ws hL hRows hR
  refine ⟨u,runCopies [(src,fjCellColumn)] ws,_,hRun,hData,runCopies_length _ _,hLeft,hRight,?_,?_⟩
  · rw [bankNumbers,runCopies_column]
    rfl
  · intro k hk
    simp [bankNumbers,runCopies_column,copyOrigin,hk]

theorem graph_choose_first {N : ℕ} (mode : DfaRecord) (f : Bool) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hZero : bankNumbers ws initZero=0) (hF : bankNumbers ws fjFinalColumn=(if f then 1 else 0))
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let src := if f then graphTrueSource mode else graphFalseSource mode
    ∃ u out debit, AlignedRun (graphChoose mode) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=bankNumbers ws src ∧
      ∀ k,k≠fjCellColumn → bankNumbers out k=bankNumbers ws k := by
  let src := if f then graphTrueSource mode else graphFalseSource mode
  obtain ⟨u,out,d,hR0,hData,hLen,hA,hB,hC,hKeep⟩ := graph_cell_copy_first x i b t ws src hL hRows hR
  have eq : graphBitGuard.all (registerTest ws)=f := by
    have h : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
    cases f <;> simp [graphBitGuard,registerTest,h,hZero,hF]
  have hSel : AlignedRun (selectedRoutine (graphCellCopy (graphTrueSource mode))
      (graphCellCopy (graphFalseSource mode)) (graphBitGuard.all (registerTest ws)))
      x i (b+1) (b+1+128*ws.length) d t u := by
    rw [eq]
    cases f <;> exact hR0
  exact ⟨u,out,_,conditional_call_same_tape initZero graphBitGuard _ _
    x i b t u ws hL hRows hR hSel,hData,hLen,hA,hB,hC,hKeep⟩

set_option maxHeartbeats 2000000 in
/-- Both selected source classes implement the exact numeric cell
with the usual aligned input head and a protected caller frame. -/
theorem graph_selected_cell_from_query {N n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (target : Fin n)
    (query : GraphQueryContract Q x mode e target) (p : Fin (n+1)) (a : Fin n)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hFit : N<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun (graphCellWith mode Q) x 0 (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=graphCellResult mode e target p a ∧
      ∀ k,GraphCellStable k → bankNumbers out k=bankNumbers ws k := by
  let cap := b+1+128*ws.length
  have hGuard : graphSinkGuard.all (registerTest ws)=decide (p.val=n) := by
    have h : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
    simp [graphSinkGuard,registerTest,h,hRow,hN]
  by_cases hp : p.val<n
  · let q : Fin n := ⟨p.val,hp⟩
    let f := graphRecordBit mode e target q a
    obtain ⟨tA,wA,d,hQA,hDataA,hLenA,hLA,hRA,hF,hKeepA⟩ :=
      query q a b t ws hN hM hW hRow hCol hZ hOne hFit hL hRows hR
    have keep (k : Fin 128) (hk : GraphCellStable k) : bankNumbers wA k=bankNumbers ws k :=
      hKeepA k hk
    have hz := (keep initZero (by decide)).trans hZ
    obtain ⟨u,out,d',hCh,hData,hLen,hLB,hRB,hC,hKeepB⟩ :=
      graph_choose_first mode f x 0 b tA wA hz hF hLA hDataA (by rwa [hLenA])
    rw [hLenA] at hCh hRB
    have hOff : graphSinkGuard.all (registerTest ws)=false := by
      rw [hGuard]; exact decide_eq_false (by omega)
    have hSel : AlignedRun (selectedRoutine (graphCellCopy (graphFalseSource mode))
        (Q.thenCall (graphChoose mode)) (graphSinkGuard.all (registerTest ws)))
        x 0 (b+1) cap (d+d'+1) t u := by
      rw [hOff]
      simpa only [Nat.add_right_comm] using hQA.then hCh
    refine ⟨u,out,_,conditional_call_same_tape initZero graphSinkGuard _ _ x 0 b t u ws
      hL hRows hR hSel,hData,hLen.trans hLenA,hLB,hRB,?_,fun k hk => (hKeepB k hk.1).trans (keep k hk)⟩
    change bankNumbers out fjCellColumn=graphCellResult mode e target p a
    rw [hC]
    cases mode
    · change bankNumbers wA (if decide (q=target) then graphTrueSource .finalFlag
          else graphFalseSource .finalFlag)=(if final target p then 1 else 0)
      have hpq : p=live target ↔ q=target := by
        constructor
        · intro h
          exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) h)
        · intro h
          exact Fin.ext (congrArg (fun z : Fin n => z.val) h)
      simp only [final,hpq]
      cases he : decide (q=target)
      · simpa [he,graphFalseSource] using (keep initZero (by decide)).trans hZ
      · simpa [he,graphTrueSource] using (keep fjDivOneCol (by decide)).trans hOne
    · change bankNumbers wA (if e q a then graphTrueSource .transition else graphFalseSource .transition)=(step e p a).val
      unfold step
      simp only [dif_pos hp]
      cases he : e q a
      · simpa [he,graphFalseSource,q,sink] using (keep initN (by decide)).trans hN
      · simpa [he,graphTrueSource,q,live] using (keep fjReadLetter (by decide)).trans hCol
  · have he : p.val=n := by have := p.isLt; omega
    have hOn : graphSinkGuard.all (registerTest ws)=true := by simp [hGuard,he]
    obtain ⟨u,out,d,hA,hData,hLen,hLA,hRA,hC,hKeep⟩ :=
      graph_cell_copy_first x 0 b t ws (graphFalseSource mode) hL hRows hR
    have hSel : AlignedRun (selectedRoutine (graphCellCopy (graphFalseSource mode))
        (Q.thenCall (graphChoose mode)) (graphSinkGuard.all (registerTest ws)))
        x 0 (b+1) cap d t u := by
      rw [hOn]
      exact hA
    refine ⟨u,out,_,conditional_call_same_tape initZero graphSinkGuard _ _ x 0 b t u ws
      hL hRows hR hSel,hData,hLen,hLA,hRA,?_,fun k hk => hKeep k hk.1⟩
    rw [hC]
    cases mode
    · have hq : p≠live target := by
        intro h
        have h' : p.val=target.val := congrArg Fin.val h
        have := target.isLt
        omega
      simp only [graphFalseSource,graphCellResult,final,decide_eq_false hq,if_false]
      exact hZ
    · simpa [graphFalseSource,graphCellResult,step,hp,sink] using hN


theorem graph_selected_cell_first {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target : Fin n) (p : Fin (n+1)) (a : Fin n)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hFit : (encodeGraph e start target).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := listInput (encodeGraph e start target)
    ∃ u out debit, AlignedRun (graphCell mode) x 0 (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=graphCellResult mode e target p a ∧
      ∀ k,GraphCellStable k → bankNumbers out k=bankNumbers ws k  :=
  graph_selected_cell_from_query mode e (graphQuery mode) (listInput (encodeGraph e start target))
    target (explicit_graph_query_contract mode e start target) p a b t ws
    hN hM hW hRow hCol hZ hOne hFit hL hRows hR


open TwoTrack.WriteOnlyOutput

def graphSelectedBitWriterWith (mode : DfaRecord) (Q : AlignedRoutine) :=
  let C := graphCellWith mode Q
  linkWriter C.silentWriter fjEmitReady C.stop (fun _ => fjEmitReady.machine.initial)
def graphSelectedBitExitWith (mode : DfaRecord) (Q : AlignedRoutine) :
    Fin (virtualControls (graphSelectedBitWriterWith mode Q).machine)→Bool := secondExit fjEmitReadyExit

def graphSelectedBitWriter (mode : DfaRecord) := graphSelectedBitWriterWith mode (graphQuery mode)
def graphSelectedBitExit (mode : DfaRecord) := graphSelectedBitExitWith mode (graphQuery mode)

/-- Emit one chosen bit of the true numeric result: the destination
state, a sink code, or a Boolean final flag. -/
theorem graph_selected_bit_from_query {N n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (Q : AlignedRoutine) (x : Fin N→Bool) (target : Fin n)
    (query : GraphQueryContract Q x mode e target) (p : Fin (n+1)) (a : Fin n)
    (b j : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hBit : bankNumbers ws fjBitRemainderCol=j) (hBitFit : j<ws.length)
    (hFit : N<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit pc, WriterCall (graphSelectedBitWriterWith mode Q) x (graphSelectedBitExitWith mode Q)
      (b+1+128*ws.length) debit (alignedAt (graphSelectedBitWriterWith mode Q).machine.initial 0 (b+1) t)
      (alignedAt pc 0 (b+1) u) [(graphCellResult mode e target p a).testBit j] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      ∀ k,GraphCellStable k → FjBitStable k → bankNumbers out k=bankNumbers ws k := by
  obtain ⟨tA,wA,da,hA,hDataA,hLenA,hLA,hRA,hCell,hKeepA⟩ :=
    graph_selected_cell_from_query mode e Q x target query p a b t ws hN hM hW hRow hCol hZ hOne hFit hL hRows hR
  obtain ⟨u,out,db,pc,hB,hDataB,hLenB,hLB,hRB,hKeepB⟩ :=
    fj_emit_bit_first x 0 b tA wA j ((hKeepA _ (by decide)).trans hZ)
      ((hKeepA _ (by decide)).trans hOne) ((hKeepA _ (by decide)).trans hBit)
      (by rwa [hLenA]) hLA hDataA (by rwa [hLenA])
  rw [hLenA,hCell] at hB
  rw [hLenA] at hRB
  obtain ⟨_,hSilent⟩ := hA.silent_call
  have hOut := WriterCall.link (resume:=fun _ => fjEmitReady.machine.initial) 0 hSilent hB
  exact ⟨u,out,_,rightPC pc,hOut,hDataB,hLenB.trans hLenA,hLB,hRB,
    fun k hk hkb => (hKeepB k hkb).trans (hKeepA k hk)⟩

theorem graph_selected_bit_first {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target : Fin n) (p : Fin (n+1)) (a : Fin n)
    (b j : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=n) (hW : bankNumbers ws initW=1)
    (hRow : bankNumbers ws fjReadState=p.val) (hCol : bankNumbers ws fjReadLetter=a.val)
    (hZ : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hBit : bankNumbers ws fjBitRemainderCol=j) (hBitFit : j<ws.length)
    (hFit : (encodeGraph e start target).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := listInput (encodeGraph e start target)
    ∃ u out debit pc, WriterCall (graphSelectedBitWriter mode) x (graphSelectedBitExit mode)
      (b+1+128*ws.length) debit (alignedAt (graphSelectedBitWriter mode).machine.initial 0 (b+1) t)
      (alignedAt pc 0 (b+1) u) [(graphCellResult mode e target p a).testBit j] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      ∀ k,GraphCellStable k → FjBitStable k → bankNumbers out k=bankNumbers ws k  :=
  graph_selected_bit_from_query mode e (graphQuery mode) (listInput (encodeGraph e start target))
    target (explicit_graph_query_contract mode e start target) p a b j t ws
    hN hM hW hRow hCol hZ hOne hBit hBitFit hFit hL hRows hR

end P13.Diagnostics.ReachabilityDFA
