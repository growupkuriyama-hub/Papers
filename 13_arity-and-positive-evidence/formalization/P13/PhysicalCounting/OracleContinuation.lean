import P13.PhysicalRawEdgeBinary
import P13.PhysicalCounting.TwoTrackDeterministicCall

/-! An exact accepting-continuation contract for a physical diagnostic
edge call under arbitrary choices of an enclosing counter. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem compiled_prefix_edge_then {C inputN n m w b c r : ℕ} (L : RunningEdgeLayout C)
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
    (next : Source r c) (resume : Fin (rawEdgeOracle L).control→Fin r) (defaultChoice : Fin c)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let M := (rawEdgeOracle L).code
    let stop := (rawEdgeOracle L).stop
    let cap := origin+1+C*ws.length
    let driver := compile (link (singleChoice M c) next stop resume)
    let initial := encode (mapConfig leftPC (alignedAt M.initial 0 (origin+1) t))
    ∃ (pc : Fin (rawEdgeOracle L).control) (z : ℕ→Symbol),
      CallerEdgeAnswer L origin ws (ordinalEdge d left right) z ∧
      ((∃ as,Within driver x (2*cap+1) initial as ∧ read (unboundedStep driver x) initial as=none) ↔
        ∃ as, BoundedTrace next x cap (alignedAt (resume pc) 0 (origin+1) z) as ∧
          read (TwoTrack.step next x) (alignedAt (resume pc) 0 (origin+1) z) as=none) := by
  obtain ⟨z,hRun,hPost⟩ := physical_prefix_edge_first L left right h d x table hProtect hEntryProtect
    hDisjoint hPrevL hPrevR hConst origin t ws hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr
  obtain ⟨pc,as,_,hS,hE⟩ := hRun.trace
  refine ⟨pc,z,hPost,?_⟩
  exact compiled_deterministic_call_iff (rawEdgeOracle L).code next (rawEdgeOracle L).stop resume
    x defaultChoice hE hS

theorem compiled_raw_edge_then {C n m w b c r : ℕ} (L : RunningEdgeLayout C)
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
    (next : Source r c) (resume : Fin (rawEdgeOracle L).control→Fin r) (defaultChoice : Fin c)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let M := (rawEdgeOracle L).code
    let stop := (rawEdgeOracle L).stop
    let x := raw h d
    let cap := origin+1+C*ws.length
    let driver := compile (link (singleChoice M c) next stop resume)
    let initial := encode (mapConfig leftPC (alignedAt M.initial 0 (origin+1) t))
    ∃ (pc : Fin (rawEdgeOracle L).control) (z : ℕ→Symbol),
      CallerEdgeAnswer L origin ws (ordinalEdge d left right) z ∧
      ((∃ as,Within driver x (2*cap+1) initial as ∧ read (unboundedStep driver x) initial as=none) ↔
        ∃ as, BoundedTrace next x cap (alignedAt (resume pc) 0 (origin+1) z) as ∧
          read (TwoTrack.step next x) (alignedAt (resume pc) 0 (origin+1) z) as=none) := by
  exact compiled_prefix_edge_then L left right h d (raw h d) (raw_dense_prefix h d) hProtect hEntryProtect hDisjoint hPrevL hPrevR hConst
    origin t ws hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap next resume defaultChoice hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
