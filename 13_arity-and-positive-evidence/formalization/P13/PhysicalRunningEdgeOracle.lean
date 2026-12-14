import P13.PhysicalPreparedTableOracle
import P13.PhysicalRunningGuardDispatch

/-! One physical running-to-running edge oracle. It starts with the
decoded fields and a prepared predecessor register; all comparison,
leaf selection, source-table lookup and answer publication are part
of the same fixed binary-tape program. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

structure RunningEdgeLayout (C : ℕ) where
  e : Fin CellWorkSize↪Fin C
  left : Fin 14↪Fin C
  right : Fin 14↪Fin C
  zero : Fin C
  one : Fin C
  two : Fin C
  full : Fin C
  prev : Fin C
  width : Fin C
  alphabet : Fin C
  stride : Fin C
  output : Fin C

def RunningEdgeLayout.port {C : ℕ} (L : RunningEdgeLayout C) :=
  guardPortColumns L.left L.right L.zero L.one L.two L.full L.prev

def RunningEdgeLayout.query {C : ℕ} (L : RunningEdgeLayout C) (scan : Bool) : TableQueryLayout C :=
  ⟨L.e,L.zero,L.stride,(if scan then L.alphabet else L.left (fieldColumn .b)),
   L.left (fieldColumn (if scan then .x else .p)),L.width,L.one,
   L.left (fieldColumn (if scan then .y else .q)),L.right (fieldColumn .x),
   L.right (fieldColumn .y),L.output⟩

def RunningEdgeLayout.job {C : ℕ} (L : RunningEdgeLayout C) : RunningRoute→AlignedRoutine
  | .reject => copyRoutine L.zero [(L.zero,L.output)]
  | .accept => copyRoutine L.zero [(L.one,L.output)]
  | .single => preparedTableOracle (L.query false) false
  | .scan => preparedTableOracle (L.query true) true

def runningEdgeOracle {C : ℕ} (L : RunningEdgeLayout C) : AlignedRoutine :=
  (runningGuards L.port).calls L.zero L.job

def RunningEdgeLayout.protect {C : ℕ} (L : RunningEdgeLayout C) : Prop :=
  ∀ k,k∈(L.query true).sources ∨ k∈(L.query false).sources → k∉Set.range L.e

def RunningEdgeLayout.cost {C n m b : ℕ} (L : RunningEdgeLayout C) (u : RunningFields n m b)
    (rows width : ℕ) : RunningRoute→ℕ
  | .reject | .accept => 4*(C*rows)+3
  | .single => (L.query false).plan.length*(4*(C*rows)+3)+1+
       letterCallDebit C rows n m width (fieldValue u .p) (fieldValue u .q) (fieldValue u .b)
  | .scan => (L.query true).plan.length*(4*(C*rows)+3)+1+scanCallDebit C rows n m width

def EdgeAnswer {C : ℕ} (L : RunningEdgeLayout C) (origin : ℕ) (input : List (Row C))
    (result : Bool) (t : ℕ→Symbol) : Prop :=
  ∃ out, Rows t (origin+1) out ∧ out.length=input.length ∧
    value (column L.output out)=(if result then 1 else 0) ∧
    (∀ k,k∉Set.range L.e → k≠L.output → column k out=column k input) ∧
    t origin=marker ∧ t (origin+1+C*input.length)=marker

theorem answer_constant_first {C n : ℕ} (L : RunningEdgeLayout C) (x : Fin n→Bool)
    (truth : Bool) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun (L.job (if truth then .accept else .reject)) x 0 (origin+1) (origin+1+C*ws.length)
      (4*(C*ws.length)+3) t z ∧ EdgeAnswer L origin ws truth z := by
  let a := if truth then L.one else L.zero
  obtain ⟨z,hRun,hRows,hL,hR⟩ :=
    copy_routine_first L.zero [(a,L.output)] x 0 origin t ws hl hw hr
  have hJob : L.job (if truth then .accept else .reject)=copyRoutine L.zero [(a,L.output)] := by
    cases truth <;> rfl
  refine ⟨z,hJob.symm ▸ ?_,⟨runCopies [(a,L.output)] ws,hRows,runCopies_length _ _,?_,?_,hL,hR⟩⟩
  · simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using hRun
  · rw [runCopies_column]
    simp only [copyOrigin,if_true]
    cases truth <;> simp [a,hZ,hO]
  · intro k _ hk
    exact runCopies_protect _ _ k (by intro ab hb; simp at hb; simpa [hb] using hk)

theorem physical_running_prefix_edge_first {C inputN n m w b : ℕ} (L : RunningEdgeLayout C) (hProtect : L.protect)
    (u v : RunningFields n m b) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readOrdinalFields L.left ws=expectedFields u)
    (hNew : readOrdinalFields L.right ws=expectedFields v)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hP : value (column L.prev ws)=fieldValue u .fuel-1)
    (hWidth : value (column L.width ws)=w) (hAlphabet : value (column L.alphabet ws)=m)
    (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun (runningEdgeOracle L) x 0 (origin+1) (origin+1+C*ws.length)
      ((runningGuards L.port).debit ws (L.cost u ws.length w)) t z ∧
      EdgeAnswer L origin ws (enabledIndexed d (some (some u)) (some (some v))) z := by
  have hRep := decoded_ports_exact L.left L.right L.zero L.one L.two L.full L.prev u v ws hOld hNew hZ hO hT hF hP
  apply running_guard_dispatch L.port L.zero u v L.job (L.cost u ws.length w) d x 0 origin t ws
    (EdgeAnswer L origin ws) hRep hl hw hr
  intro route prep hL hRows hR
  cases route with
  | reject => exact answer_constant_first L x false origin prep ws hZ hO hL hRows hR
  | accept => exact answer_constant_first L x true origin prep ws hZ hO hL hRows hR
  | single =>
    have hData : (L.query false).hasInput (.one u.2.1.b) w u.2.1.pair.1 u.2.1.pair.2
        v.2.2.1.1 v.2.2.1.2 ws :=
      ⟨hZ,hStride,decoded_field_register L.left u ws hOld .b,
        decoded_field_register L.left u ws hOld .p, hWidth,hO,decoded_field_register L.left u ws hOld .q,
        decoded_field_register L.right v ws hNew .x,decoded_field_register L.right v ws hNew .y⟩
    obtain ⟨z,out,hRun,hOut,hN,hVal,hFrame,hL',hR'⟩ :=
      prepared_prefix_table_oracle (L.query false) (fun k hk => hProtect k (.inr hk)) h d x table
        u.2.1.pair.1 u.2.1.pair.2 v.2.2.1.1 v.2.2.1.2 (.one u.2.1.b) origin prep ws
        hWpos hData hFit hCap hL hRows hR
    exact ⟨z,hRun,out,hOut,hN,hVal,hFrame,hL',hR'⟩
  | scan =>
    have hData : (L.query true).hasInput (QueryMode.all (m:=m)) w u.2.2.1.1 u.2.2.1.2
        v.2.2.1.1 v.2.2.1.2 ws :=
      ⟨hZ,hStride,hAlphabet,decoded_field_register L.left u ws hOld .x,hWidth,hO,
        decoded_field_register L.left u ws hOld .y,decoded_field_register L.right v ws hNew .x,
        decoded_field_register L.right v ws hNew .y⟩
    obtain ⟨z,out,hRun,hOut,hN,hVal,hFrame,hL',hR'⟩ :=
      prepared_prefix_table_oracle (L.query true) (fun k hk => hProtect k (.inl hk)) h d x table
        u.2.2.1.1 u.2.2.1.2 v.2.2.1.1 v.2.2.1.2 .all origin prep ws hWpos hData hFit hCap hL hRows hR
    exact ⟨z,hRun,out,hOut,hN,hVal,hFrame,hL',hR'⟩

theorem physical_running_edge_first {C n m w b : ℕ} (L : RunningEdgeLayout C) (hProtect : L.protect)
    (u v : RunningFields n m b) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readOrdinalFields L.left ws=expectedFields u)
    (hNew : readOrdinalFields L.right ws=expectedFields v)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hP : value (column L.prev ws)=fieldValue u .fuel-1)
    (hWidth : value (column L.width ws)=w) (hAlphabet : value (column L.alphabet ws)=m)
    (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ z, AlignedRun (runningEdgeOracle L) (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      ((runningGuards L.port).debit ws (L.cost u ws.length w)) t z ∧
      EdgeAnswer L origin ws (enabledIndexed d (some (some u)) (some (some v))) z := by
  exact physical_running_prefix_edge_first L hProtect u v h d (raw h d) (raw_dense_prefix h d) origin t ws hOld hNew hZ hO hT hF hP
    hWidth hAlphabet hStride hWpos hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
