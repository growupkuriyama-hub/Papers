import P13.PhysicalDiagnosticCapacity

/-! The complete prepared raw edge call compiled into actual binary
work-tape steps, with a uniform debit and a caller-register frame. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem compiled_prefix_edge_oracle {C inputN n m w b : ℕ} (L : RunningEdgeLayout C)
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
    let M := (rawEdgeOracle L).code
    let cap := origin+1+C*ws.length
    let initial := encode (alignedAt M.initial 0 (origin+1) t)
    ∃ (as : List (Fin 1)) (pc : Fin (rawEdgeOracle L).control) (z : ℕ→Symbol),
      as.length≤4*rawEdgeGlobalDebit C ws.length n m w b ∧
      Within (compile M) x (2*cap+1) initial as ∧
      read (unboundedStep (compile M) x) initial as=encode (alignedAt pc 0 (origin+1) z) ∧
      (rawEdgeOracle L).stop pc=true ∧ CallerEdgeAnswer L origin ws (ordinalEdge d left right) z := by
  obtain ⟨z,hRun,hPost⟩ := physical_prefix_edge_first L left right h d x table hProtect hEntryProtect
    hDisjoint hPrevL hPrevR hConst origin t ws hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr
  obtain ⟨pc,as,hTime,hS,hE⟩ := hRun.trace
  have hDebit := hTime.trans (raw_edge_debit_le L ws _ _)
  obtain ⟨hBounds,hRun'⟩ := compile_named_exit hS hE
  refine ⟨expand as,pc,z,?_,hBounds,hRun',hE.at_end,hPost⟩
  rw [Counter.expand_length]
  exact Nat.mul_le_mul_left 4 hDebit

theorem compiled_raw_edge_oracle {C n m w b : ℕ} (L : RunningEdgeLayout C)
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
    let M := (rawEdgeOracle L).code
    let x := raw h d
    let cap := origin+1+C*ws.length
    let initial := encode (alignedAt M.initial 0 (origin+1) t)
    ∃ (as : List (Fin 1)) (pc : Fin (rawEdgeOracle L).control) (z : ℕ→Symbol),
      as.length≤4*rawEdgeGlobalDebit C ws.length n m w b ∧
      Within (compile M) x (2*cap+1) initial as ∧
      read (unboundedStep (compile M) x) initial as=encode (alignedAt pc 0 (origin+1) z) ∧
      (rawEdgeOracle L).stop pc=true ∧ CallerEdgeAnswer L origin ws (ordinalEdge d left right) z := by
  exact compiled_prefix_edge_oracle L left right h d (raw h d) (raw_dense_prefix h d) hProtect hEntryProtect hDisjoint hPrevL hPrevR hConst
    origin t ws hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
