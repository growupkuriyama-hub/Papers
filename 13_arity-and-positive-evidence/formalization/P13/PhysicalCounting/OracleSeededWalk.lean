import P13.PhysicalCounting.OracleBankSeed

/-! A selected walk step can reinitialize all disposable oracle
scratch from the actual ordinal registers. Inductive counting can
repeat the same leaf call with new source and candidate vertices. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def seededWalkMove {C : ℕ} (L : RunningEdgeLayout C) (S T : SeedSources C)
    (current candidate : Fin C) : AlignedRoutine :=
  (seededRawPair L.left L.right S T).thenCall
    ((rawEdgeOracle L).thenCall (followVisitedEdge L current candidate))

theorem physical_prefix_seeded_walk_move {C inputN n m w b : ℕ} (L : RunningEdgeLayout C)
    (current candidate : Fin C) (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (S T : SeedSources C) (hOld : SeedBankReady S left ws) (hNew : SeedBankReady T right ws)
    (hSeedProtect : ∀ k∈S.cols ++ T.cols,k∉Set.range L.left ∧ k∉Set.range L.right)
    (hCurrOut : OutsideEdgeWork L current) (hCandOut : OutsideEdgeWork L candidate)
    (hOneOut : OutsideEdgeWork L L.one)
    (hCurr : value (column current ws)=left.val) (hCand : value (column candidate ws)=right.val)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (seededWalkMove L S T current candidate) x 0 (origin+1) (origin+1+C*ws.length)
      (seedPairCost L.left L.right S T ws.length+1+
        (rawEdgeGlobalDebit C ws.length n m w b+1+(2*(4*(C*ws.length)+3)+1))) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      value (column current out)=(adjacencyStep (ordinalEdge d) left right).val ∧
      (∀ k,OutsideEdgeWork L k → k≠current → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  obtain ⟨s,mid,hSeed,hMid,hN,hLRaw,hRRaw,hKeep,hL,hR⟩ :=
    seed_raw_pair_first L.left L.right S T left right x 0 origin t ws hDisjoint hSeedProtect
      hOld hNew hl hw hr
  have hR' : s (origin+1+C*mid.length)=marker := by rw [hN]; exact hR
  have hc (k : Fin C) (hk : k∈L.callerConsts) : value (column k mid)=value (column k ws) :=
    congrArg value (hKeep k (hConst k hk).1 (hConst k hk).2.1)
  have hm (k : Fin C) (hk : OutsideEdgeWork L k) : value (column k mid)=value (column k ws) :=
    congrArg value (hKeep k hk.1 hk.2.1)
  obtain ⟨z,out,hMove,hOut,hLen,hVal,hFrame,hZL,hZR⟩ :=
    physical_prefix_walk_selected_move L current candidate left right h d x table hProtect hEntryProtect hDisjoint hPrevL
      hPrevR hConst origin s mid hLRaw hRRaw hCurrOut hCandOut hOneOut
      ((hm _ hCurrOut).trans hCurr) ((hm _ hCandOut).trans hCand)
      ((hc _ (by simp [RunningEdgeLayout.callerConsts])).trans hZ)
      ((hc _ (by simp [RunningEdgeLayout.callerConsts])).trans hO)
      ((hc _ (by simp [RunningEdgeLayout.callerConsts])).trans hT)
      ((hc _ (by simp [RunningEdgeLayout.callerConsts])).trans hF)
      ((hc _ (by simp [RunningEdgeLayout.callerConsts])).trans hWidth)
      ((hc _ (by simp [RunningEdgeLayout.callerConsts])).trans hAlphabet)
      ((hc _ (by simp [RunningEdgeLayout.callerConsts])).trans hStride)
      hWpos (hN.symm ▸ hFit) (hN.symm ▸ hCap) hL hMid hR'
  rw [hN] at hMove hLen hZR
  exact ⟨z,out,hSeed.then hMove,hOut,hLen,hVal,(fun k hk hneq => (hFrame k hk hneq).trans (hKeep k hk.1 hk.2.1)),hZL,hZR⟩

theorem physical_seeded_walk_move {C n m w b : ℕ} (L : RunningEdgeLayout C)
    (current candidate : Fin C) (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (S T : SeedSources C) (hOld : SeedBankReady S left ws) (hNew : SeedBankReady T right ws)
    (hSeedProtect : ∀ k∈S.cols ++ T.cols,k∉Set.range L.left ∧ k∉Set.range L.right)
    (hCurrOut : OutsideEdgeWork L current) (hCandOut : OutsideEdgeWork L candidate)
    (hOneOut : OutsideEdgeWork L L.one)
    (hCurr : value (column current ws)=left.val) (hCand : value (column candidate ws)=right.val)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (seededWalkMove L S T current candidate) (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      (seedPairCost L.left L.right S T ws.length+1+
        (rawEdgeGlobalDebit C ws.length n m w b+1+(2*(4*(C*ws.length)+3)+1))) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      value (column current out)=(adjacencyStep (ordinalEdge d) left right).val ∧
      (∀ k,OutsideEdgeWork L k → k≠current → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  exact physical_prefix_seeded_walk_move L current candidate left right h d (raw h d) (raw_dense_prefix h d) hProtect hEntryProtect hDisjoint hPrevL hPrevR hConst origin t ws S T hOld hNew hSeedProtect hCurrOut hCandOut hOneOut hCurr hCand hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
