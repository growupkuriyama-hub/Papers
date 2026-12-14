import P13.PhysicalTerminalEdgeOracle
import P13.PhysicalSelectedGuards

/-! The physical diagnostic edge oracle for all vertex codes.
Numeric kind tests choose a single branch. A running branch decodes
only the active ordinal(s), the actual table reader supplies any
letter predicate, and the final bit is written on the caller's tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def RunningEdgeLayout.dispatch {C : ℕ} (L : RunningEdgeLayout C) : VertexRoute→AlignedRoutine
  | .deny => L.job .reject
  | .entry => L.entryCall
  | .finish => L.finishCall
  | .inner => L.alignedRaw

def RunningEdgeLayout.kindTree {C : ℕ} (L : RunningEdgeLayout C) : GuardTree C VertexRoute :=
  kindGuards (L.left 5) (L.right 5) L.zero L.one

def rawEdgeOracle {C : ℕ} (L : RunningEdgeLayout C) : AlignedRoutine :=
  L.kindTree.calls L.zero L.dispatch

def readyRaw {C n m b : ℕ} (L : Fin 14↪Fin C) (ord : Fin (vertexWidth n m b))
    (ws : List (Row C)) : Prop :=
  value (column (L 5) ws)=ord.val ∧
    ∀ k,k≠1 → k≠5 → value (column (L k) ws)=diagnosticInput n m b 0 k

theorem fields_rank_codec {n m b : ℕ} (u : RunningFields n m b) :
    vertexCodec n m b (fieldsRank u)=some (some u) :=
  running_rank_decode u.1 u.2.1.pair.1 u.2.1.pair.2 u.2.1.2.1 u.2.1.a u.2.1.b u.2.2.1.1 u.2.2.1.2 u.2.2.2

theorem decoded_raw_ready {C n m b : ℕ} (L : Fin 14↪Fin C) (ord : Fin (vertexWidth n m b))
    (u : RunningFields n m b) (ws : List (Row C)) (h : readyRaw L ord ws)
    (hv : vertexCodec n m b ord=some (some u)) : readyOrdinal L u ws := by
  have he := (vertexCodec n m b).injective (hv.trans (fields_rank_codec u).symm)
  exact ⟨h.1.trans (congrArg Fin.val he),h.2⟩

theorem kind_entry_fields {n m b : ℕ} {u v : Vertex (Fin n) (Fin m) b}
    (h : kindRoute (diagnosticKind u) (diagnosticKind v)=.entry) :
    u=Stream.Config.start ∧ ∃ fields : RunningFields n m b,v=some (some fields) := by
  rcases u with _|(_|u) <;> rcases v with _|(_|v) <;> try contradiction
  exact ⟨rfl,v,rfl⟩

theorem kind_finish_fields {n m b : ℕ} {u v : Vertex (Fin n) (Fin m) b}
    (h : kindRoute (diagnosticKind u) (diagnosticKind v)=.finish) :
    v=Stream.Config.accept ∧ ∃ fields : RunningFields n m b,u=some (some fields) := by
  rcases u with _|(_|u) <;> rcases v with _|(_|v) <;> try contradiction
  exact ⟨rfl,u,rfl⟩

theorem kind_inner_fields {n m b : ℕ} {u v : Vertex (Fin n) (Fin m) b}
    (h : kindRoute (diagnosticKind u) (diagnosticKind v)=.inner) :
    ∃ a z : RunningFields n m b,u=some (some a) ∧ v=some (some z) := by
  rcases u with _|(_|u) <;> rcases v with _|(_|v) <;> try contradiction
  exact ⟨u,v,rfl,rfl⟩

def rawEdgeDebit {C n m b : ℕ} (L : RunningEdgeLayout C) (rows w : ℕ) :
    Vertex (Fin n) (Fin m) b→Vertex (Fin n) (Fin m) b→VertexRoute→ℕ
  | _,some (some v),.entry =>
    ordinalFieldDebit v C rows+1+(L.entryGate.length*(4*(C*rows)+3)+1+TerminalLeafDebit L v rows w)
  | some (some u),_,.finish =>
    ordinalFieldDebit u C rows+1+(L.finishGate.length*(4*(C*rows)+3)+1+(4*(C*rows)+3))
  | some (some u),some (some v),.inner =>
    (ordinalFieldDebit u C rows+1+ordinalFieldDebit v C rows)+1+
      ((3*(4*(C*rows)+3)+2)+1+L.bound u rows w)
  | _,_,_ => 4*(C*rows)+3

theorem physical_prefix_edge_first {C inputN n m w b : ℕ} (L : RunningEdgeLayout C)
    (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readyRaw L.left left ws) (hNew : readyRaw L.right right ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let u := vertexCodec n m b left
    let v := vertexCodec n m b right
    ∃ z, AlignedRun (rawEdgeOracle L) x 0 (origin+1) (origin+1+C*ws.length)
      (L.kindTree.debit ws (rawEdgeDebit L ws.length w u v)) t z ∧
      CallerEdgeAnswer L origin ws (ordinalEdge d left right) z := by
  let u := vertexCodec n m b left
  let v := vertexCodec n m b right
  let post := fun (_ : VertexRoute) => CallerEdgeAnswer L origin ws (enabledIndexed d u v)
  have hKind : L.kindTree.select ws=kindRoute (diagnosticKind u) (diagnosticKind v) :=
    kind_guards_ordinal _ _ _ _ ws left right hOld.1 hNew.1 hZ hO
  apply L.kindTree.correct_selected L.zero L.dispatch (rawEdgeDebit L ws.length w u v)
    x 0 origin t ws post hl hw hr
  intro s hL hRows hR
  rw [hKind]
  cases hh : kindRoute (diagnosticKind u) (diagnosticKind v) with
  | deny =>
    obtain ⟨z,hRun,hOut⟩ := answer_constant_first L x false origin s ws hZ hO hL hRows hR
    have he := no_edge_when_kind_denies d u v hh
    have hCost : rawEdgeDebit L ws.length w u v .deny=4*(C*ws.length)+3 := by
      rcases u with _|(_|_) <;> rcases v with _|(_|_) <;> rfl
    refine ⟨z,?_,?_⟩
    · rw [hCost]; exact hRun
    · unfold post; rw [he]; exact hOut.caller
  | entry =>
    obtain ⟨hS,a,hA⟩ := kind_entry_fields hh
    have hReady := decoded_raw_ready L.right right a ws hNew hA
    obtain ⟨z,hRun,hOut⟩ :=
      physical_entry_prefix_edge_first L a hEntryProtect (fun k hk => (hConst k hk).2.1) h d x table origin s ws
        hReady hZ hO hT hF hWidth hStride hWpos hFit hCap hL hRows hR
    refine ⟨z,?_,?_⟩
    · rw [hS,hA]; exact hRun
    · unfold post; rw [hS,hA]; exact hOut
  | finish =>
    obtain ⟨hV,a,hA⟩ := kind_finish_fields hh
    have hReady := decoded_raw_ready L.left left a ws hOld hA
    obtain ⟨z,hRun,hOut⟩ := physical_finish_edge_first L a (fun k hk => (hConst k hk).1)
      d x origin s ws hReady hZ hO hT hL hRows hR
    refine ⟨z,?_,?_⟩
    · rw [hV,hA]; exact hRun
    · unfold post; rw [hV,hA]; exact hOut
  | inner =>
    obtain ⟨a,z,hA,hB⟩ := kind_inner_fields hh
    have hReadyL := decoded_raw_ready L.left left a ws hOld hA
    have hReadyR := decoded_raw_ready L.right right z ws hNew hB
    obtain ⟨t,hRun,out,hOut,hN,hVal,hFrame,hL',hR'⟩ :=
      physical_running_prefix_edge_framed L hProtect a z h d x table hDisjoint hPrevL hPrevR hConst origin s ws
        hReadyL hReadyR hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hL hRows hR
    refine ⟨t,?_,?_⟩
    · rw [hA,hB]; exact hRun
    · unfold post; rw [hA,hB]; exact ⟨out,hOut,hN,hVal,(fun k hk => hFrame k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2),hL',hR'⟩

theorem physical_raw_edge_first {C n m w b : ℕ} (L : RunningEdgeLayout C)
    (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readyRaw L.left left ws) (hNew : readyRaw L.right right ws)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let u := vertexCodec n m b left
    let v := vertexCodec n m b right
    ∃ z, AlignedRun (rawEdgeOracle L) (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      (L.kindTree.debit ws (rawEdgeDebit L ws.length w u v)) t z ∧
      CallerEdgeAnswer L origin ws (ordinalEdge d left right) z := by
  exact physical_prefix_edge_first L left right h d (raw h d) (raw_dense_prefix h d) hProtect hEntryProtect hDisjoint hPrevL hPrevR hConst
    origin t ws hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
