import P13.PhysicalRunningEdgeOracle
import P13.PhysicalSaturatedPredecessor

/-! Close preparation for the running-to-running edge case. The
physical call unpacks both raw ordinals, computes a saturated fuel
predecessor, performs the real guard/letter dispatch, and leaves
the exact edge bit in the caller's register. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def RunningEdgeLayout.bound {C n m b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (rows width : ℕ) : ℕ :=
  21*(4*(C*rows)+3)+4+L.cost u rows width .single+L.cost u rows width .scan

theorem running_guard_debit_le {C n m b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (ws : List (Row C)) (width : ℕ) :
    (runningGuards L.port).debit ws (L.cost u ws.length width)≤L.bound u ws.length width := by
  unfold RunningEdgeLayout.bound
  simp only [runningGuards,GuardTree.debit,guardRegisters,ticketGuard,readGuard,firstGuard,secondGuard,
    List.length_map,List.length_cons,List.length_nil]
  split_ifs <;> simp only [RunningEdgeLayout.cost] <;> omega

def RunningEdgeLayout.callerConsts {C : ℕ} (L : RunningEdgeLayout C) : List (Fin C) :=
  [L.zero,L.one,L.two,L.full,L.width,L.alphabet,L.stride]

def RunningEdgeLayout.alignedRaw {C : ℕ} (L : RunningEdgeLayout C) : AlignedRoutine :=
  ((rawDiagnosticRunning L.left L.two).thenCall (rawDiagnosticRunning L.right L.two)).thenCall
    ((saturatedPredecessor L.zero L.one (L.left (fieldColumn .fuel)) L.prev).thenCall (runningEdgeOracle L))

theorem physical_running_prefix_edge_framed {C inputN n m w b : ℕ} (L : RunningEdgeLayout C)
    (hProtect : L.protect) (u v : RunningFields n m b) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readyOrdinal L.left u ws) (hNew : readyOrdinal L.right v ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun L.alignedRaw x 0 (origin+1) (origin+1+C*ws.length)
      ((ordinalFieldDebit u C ws.length+1+ordinalFieldDebit v C ws.length)+1+
       ((3*(4*(C*ws.length)+3)+2)+1+L.bound u ws.length w)) t z ∧
      ∃ out, Rows z (origin+1) out ∧ out.length=ws.length ∧
        value (column L.output out)=(if enabledIndexed d (some (some u)) (some (some v)) then 1 else 0) ∧
        (∀ k,k∉Set.range L.left → k∉Set.range L.right → k∉Set.range L.e →
          k≠L.prev → k≠L.output → column k out=column k ws) ∧
        z origin=marker ∧ z (origin+1+C*ws.length)=marker := by
  have hTwo := hConst L.two (by simp [RunningEdgeLayout.callerConsts])
  obtain ⟨s,middle,hDecode,hRows,hLen,hLeft,hRight,hKeep,hL,hR⟩ :=
    physical_running_pair_decode L.left L.right L.two u v x 0 origin t ws hDisjoint
      hTwo.1 hT hOld hNew hl hw hr
  have hKeep' (k : Fin C) (hk : k∈L.callerConsts) : column k middle=column k ws :=
    hKeep k (hConst k hk).1 (hConst k hk).2.1
  have hzer : L.zero∈L.callerConsts := by simp [RunningEdgeLayout.callerConsts]
  have hone : L.one∈L.callerConsts := by simp [RunningEdgeLayout.callerConsts]
  have hR' : s (origin+1+C*middle.length)=marker := by rw [hLen]; exact hR
  obtain ⟨next,prep,hPred,hPrep,hLen',hPrev,hFrame,hL',hR''⟩ :=
    saturated_predecessor_first L.zero L.one (L.left (fieldColumn .fuel)) L.prev (hConst _ hzer).2.2
      (hConst _ hone).2.2 x 0 origin s middle
      ((congrArg value (hKeep' _ hzer)).trans hZ) ((congrArg value (hKeep' _ hone)).trans hO)
      hL hRows hR'
  rw [hLen] at hPred hLen' hR''
  have hConst' (k : Fin C) (hk : k∈L.callerConsts) : column k prep=column k ws :=
    (hFrame k (hConst k hk).2.2).trans (hKeep' k hk)
  have hOld' : readOrdinalFields L.left prep=expectedFields u := by
    unfold readOrdinalFields at *
    have hEq : (fun k : Fin 14 => value (column (L.left k) prep))=
        fun k : Fin 14 => value (column (L.left k) middle) := by
      funext k
      rw [hFrame (L.left k) (fun he => hPrevL ⟨k,he⟩)]
    rw [hEq,hLeft]
  have hNew' : readOrdinalFields L.right prep=expectedFields v := by
    unfold readOrdinalFields at *
    have hEq : (fun k : Fin 14 => value (column (L.right k) prep))=
        fun k : Fin 14 => value (column (L.right k) middle) := by
      funext k
      rw [hFrame (L.right k) (fun he => hPrevR ⟨k,he⟩)]
    rw [hEq,hRight]
  rw [decoded_field_register L.left u middle hLeft .fuel] at hPrev
  have hR''' : next (origin+1+C*prep.length)=marker := by rw [hLen']; exact hR''
  have hDatum (k : Fin C) (hk : k∈L.callerConsts) :
      value (column k prep)=value (column k ws) := congrArg value (hConst' k hk)
  obtain ⟨z,hRun,hOut⟩ :=
    physical_running_prefix_edge_first L hProtect u v h d x table origin next prep hOld' hNew'
      ((hDatum _ hzer).trans hZ) ((hDatum _ hone).trans hO)
      ((hDatum _ (by simp [RunningEdgeLayout.callerConsts])).trans hT)
      ((hDatum _ (by simp [RunningEdgeLayout.callerConsts])).trans hF) hPrev
      ((hDatum _ (by simp [RunningEdgeLayout.callerConsts])).trans hWidth)
      ((hDatum _ (by simp [RunningEdgeLayout.callerConsts])).trans hAlphabet)
      ((hDatum _ (by simp [RunningEdgeLayout.callerConsts])).trans hStride)
      hWpos (hLen'.symm ▸ hFit) (hLen'.symm ▸ hCap) hL' hPrep hR'''
  obtain ⟨pc,as,hTime,hS,hE⟩ := hRun.trace
  have hK := hTime.trans (running_guard_debit_le L u prep w)
  rw [hLen'] at hK hS
  have ht' : AlignedRun (runningEdgeOracle L) x 0 (origin+1) (origin+1+C*ws.length)
      (L.bound u ws.length w) next z := ⟨⟨pc,as,hK,hS,hE⟩⟩
  obtain ⟨out,hRows',hN,hVal,hLastFrame,hL'',hR''''⟩ := hOut
  rw [hLen'] at hN hR''''
  refine ⟨z,hDecode.then (hPred.then ht'),out,hRows',hN,hVal,?_,hL'',hR''''⟩
  intro k hkL hkR hkE hkP hkO
  exact (hLastFrame k hkE hkO).trans ((hFrame k hkP).trans (hKeep k hkL hkR))

theorem physical_running_raw_edge_framed {C n m w b : ℕ} (L : RunningEdgeLayout C)
    (hProtect : L.protect) (u v : RunningFields n m b) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readyOrdinal L.left u ws) (hNew : readyOrdinal L.right v ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun L.alignedRaw (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      ((ordinalFieldDebit u C ws.length+1+ordinalFieldDebit v C ws.length)+1+
       ((3*(4*(C*ws.length)+3)+2)+1+L.bound u ws.length w)) t z ∧
      ∃ out, Rows z (origin+1) out ∧ out.length=ws.length ∧
        value (column L.output out)=(if enabledIndexed d (some (some u)) (some (some v)) then 1 else 0) ∧
        (∀ k,k∉Set.range L.left → k∉Set.range L.right → k∉Set.range L.e →
          k≠L.prev → k≠L.output → column k out=column k ws) ∧
        z origin=marker ∧ z (origin+1+C*ws.length)=marker := by
  exact physical_running_prefix_edge_framed L hProtect u v h d (raw h d) (raw_dense_prefix h d) hDisjoint hPrevL hPrevR hConst origin t ws
    hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr

theorem physical_running_raw_edge_first {C n m w b : ℕ} (L : RunningEdgeLayout C)
    (hProtect : L.protect) (u v : RunningFields n m b) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readyOrdinal L.left u ws) (hNew : readyOrdinal L.right v ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun L.alignedRaw (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      ((ordinalFieldDebit u C ws.length+1+ordinalFieldDebit v C ws.length)+1+
       ((3*(4*(C*ws.length)+3)+2)+1+L.bound u ws.length w)) t z ∧
      ∃ out, Rows z (origin+1) out ∧ out.length=ws.length ∧
        value (column L.output out)=(if enabledIndexed d (some (some u)) (some (some v)) then 1 else 0) ∧
        z origin=marker ∧ z (origin+1+C*ws.length)=marker := by
  obtain ⟨z,hRun,out,hRows,hLen,hVal,_,hL,hR⟩ :=
    physical_running_raw_edge_framed L hProtect u v h d hDisjoint hPrevL hPrevR hConst origin t ws
      hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr
  exact ⟨z,hRun,out,hRows,hLen,hVal,hL,hR⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
