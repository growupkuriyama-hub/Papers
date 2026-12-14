import P13.PhysicalCounting.OracleSeededWalk

/-! Local physical countdown transition for a legal guessed vertex.
The raw edge call determines the new current state, and the same
bank then consumes exactly one unit of a positive fuel register. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def countdownTick {C : ℕ} (L : RunningEdgeLayout C) (S T : SeedSources C)
    (current candidate fuel : Fin C) : AlignedRoutine :=
  (seededWalkMove L S T current candidate).thenCall (alignedSubtract L.one fuel)

theorem physical_prefix_countdown_tick {C inputN n m w b : ℕ} (L : RunningEdgeLayout C)
    (current candidate fuel : Fin C) (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (S T : SeedSources C) (hOld : SeedBankReady S left ws) (hNew : SeedBankReady T right ws)
    (hSeedProtect : ∀ k∈S.cols ++ T.cols,k∉Set.range L.left ∧ k∉Set.range L.right)
    (hCurrOut : OutsideEdgeWork L current) (hCandOut : OutsideEdgeWork L candidate)
    (hOneOut : OutsideEdgeWork L L.one)
    (hFuelOut : OutsideEdgeWork L fuel) (hFuelNe : fuel≠current) (hOneNe : L.one≠current)
    (hCurNe : current≠fuel) (hPositive : 0<value (column fuel ws))
    (hCurr : value (column current ws)=left.val) (hCand : value (column candidate ws)=right.val)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (countdownTick L S T current candidate fuel) x 0 (origin+1) (origin+1+C*ws.length)
      ((seedPairCost L.left L.right S T ws.length+1+
        (rawEdgeGlobalDebit C ws.length n m w b+1+(2*(4*(C*ws.length)+3)+1)))+1+(4*(C*ws.length)+3)) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      value (column current out)=(adjacencyStep (ordinalEdge d) left right).val ∧
      value (column fuel out)+1=value (column fuel ws) ∧
      (∀ k,OutsideEdgeWork L k → k≠current → k≠fuel → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  obtain ⟨z,mid,hRun,hMid,hLen,hVal,hFrame,hL,hR⟩ :=
    physical_prefix_seeded_walk_move L current candidate left right h d x table hProtect hEntryProtect hDisjoint
      hPrevL hPrevR hConst origin t ws S T hOld hNew hSeedProtect hCurrOut hCandOut hOneOut hCurr hCand
      hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr
  have hFuel := congrArg value (hFrame fuel hFuelOut hFuelNe)
  have hOne := (congrArg value (hFrame L.one hOneOut hOneNe)).trans hO
  have hIn : value (column L.one mid)≤value (column fuel mid) := by
    rw [hOne,hFuel]; exact hPositive
  have hR' : z (origin+1+C*mid.length)=marker := by rw [hLen]; exact hR
  obtain ⟨u,out,hSub,hOut,hN,hSubVal,hSubFrame,hL',hR''⟩ :=
    aligned_subtract_first L.one fuel x 0 origin z mid hIn hL hMid hR'
  rw [hLen] at hSub hN hR''
  refine ⟨u,out,hRun.then hSub,hOut,hN,?_,?_,?_,hL',hR''⟩
  · rw [hSubFrame current hCurNe]
    exact hVal
  · rw [hSubVal,hOne,hFuel]
    omega
  · intro k hk hc hf
    exact (hSubFrame k hf).trans (hFrame k hk hc)

theorem physical_countdown_tick {C n m w b : ℕ} (L : RunningEdgeLayout C)
    (current candidate fuel : Fin C) (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (S T : SeedSources C) (hOld : SeedBankReady S left ws) (hNew : SeedBankReady T right ws)
    (hSeedProtect : ∀ k∈S.cols ++ T.cols,k∉Set.range L.left ∧ k∉Set.range L.right)
    (hCurrOut : OutsideEdgeWork L current) (hCandOut : OutsideEdgeWork L candidate)
    (hOneOut : OutsideEdgeWork L L.one)
    (hFuelOut : OutsideEdgeWork L fuel) (hFuelNe : fuel≠current) (hOneNe : L.one≠current)
    (hCurNe : current≠fuel) (hPositive : 0<value (column fuel ws))
    (hCurr : value (column current ws)=left.val) (hCand : value (column candidate ws)=right.val)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (countdownTick L S T current candidate fuel) (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      ((seedPairCost L.left L.right S T ws.length+1+
        (rawEdgeGlobalDebit C ws.length n m w b+1+(2*(4*(C*ws.length)+3)+1)))+1+(4*(C*ws.length)+3)) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      value (column current out)=(adjacencyStep (ordinalEdge d) left right).val ∧
      value (column fuel out)+1=value (column fuel ws) ∧
      (∀ k,OutsideEdgeWork L k → k≠current → k≠fuel → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  exact physical_prefix_countdown_tick L current candidate fuel left right h d (raw h d) (raw_dense_prefix h d) hProtect hEntryProtect hDisjoint hPrevL hPrevR hConst origin t ws S T hOld hNew hSeedProtect hCurrOut hCandOut hOneOut hFuelOut hFuelNe hOneNe hCurNe hPositive hCurr hCand hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
