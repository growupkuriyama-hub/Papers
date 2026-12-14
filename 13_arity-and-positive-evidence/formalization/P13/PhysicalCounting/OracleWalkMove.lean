import P13.PhysicalRawEdgeBinary
import P13.IndexedCountingRequests

/-! Apply one actual guessed move of the inductive-counting walk.
On a missing edge the indexed walk stutters. It never treats a
failed query as a real move. The legal guess is supplied by the
separate bounded vertex-guess command. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def followVisitedEdge {C : ℕ} (L : RunningEdgeLayout C) (current candidate : Fin C) : AlignedRoutine :=
  conditionalCall L.zero [(L.output,L.one,true)] (copyRoutine L.zero [(candidate,current)]) .skip

theorem follow_visited_edge_first {C n : ℕ} (L : RunningEdgeLayout C) (current candidate : Fin C)
    (x : Fin n→Bool) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (ok : Bool)
    (hFlag : value (column L.output ws)=(if ok then 1 else 0)) (hOne : value (column L.one ws)=1)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ z out, AlignedRun (followVisitedEdge L current candidate) x 0 (b+1) (b+1+C*ws.length)
      (2*(4*(C*ws.length)+3)+1) t z ∧ Rows z (b+1) out ∧ out.length=ws.length ∧
      column current out=column (if ok then candidate else current) ws ∧
      (∀ k,k≠current → column k out=column k ws) ∧ z b=marker ∧ z (b+1+C*ws.length)=marker := by
  let W := 4*(C*ws.length)+3
  let plan : List (RegisterTest C) := [(L.output,L.one,true)]
  let reassign := copyRoutine L.zero [(candidate,current)]
  let post := fun z => ∃ out, Rows z (b+1) out ∧ out.length=ws.length ∧
      column current out=column (if ok then candidate else current) ws ∧
      (∀ k,k≠current → column k out=column k ws) ∧ z b=marker ∧ z (b+1+C*ws.length)=marker
  have hTest : plan.all (registerTest ws)=ok := by
    cases ok <;> simp [plan,registerTest,hFlag,hOne]
  have hSel : ∀ u, Rows u (b+1) ws → (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) →
      ∃ z, AlignedRun (selectedRoutine reassign .skip (plan.all (registerTest ws))) x 0
        (b+1) (b+1+C*ws.length) W u z ∧ post z := by
    intro u hu hf
    have hL := (hf b (.inl le_rfl)).trans hl
    have hR := (hf _ (.inr (by omega))).trans hr
    rw [hTest]
    cases ok
    · have hSkip : AlignedRun .skip x 0 (b+1) (b+1+C*ws.length) W u u :=
        ⟨⟨AlignedRoutine.skip.code.initial,[],by simp,.nil (by change b+1≤b+1+C*ws.length; omega),.done rfl⟩⟩
      exact ⟨u,hSkip,ws,hu,rfl,rfl,(fun _ _ => rfl),hL,hR⟩
    · obtain ⟨z,hRun,hRows,hL',hR'⟩ := copy_routine_first L.zero [(candidate,current)] x 0 b u ws hL hu hR
      let out := runCopies [(candidate,current)] ws
      refine ⟨z,?_,out,hRows,runCopies_length _ _,?_,?_,hL',hR'⟩
      · simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] using hRun
      · change column current out=column candidate ws
        rw [runCopies_column]
        simp [copyOrigin]
      · exact fun k hk => runCopies_protect _ ws k (by intro ab he; simp at he; simpa [he] using hk)
  obtain ⟨z,hRun,hPost⟩ := conditional_guard_call L.zero plan reassign .skip x 0 b t ws post hl hw hr hSel
  obtain ⟨out,hRows,hLen,hVal,hFrame,hL,hR⟩ := hPost
  have he : plan.length*(4*(C*ws.length)+3)+1+W=2*(4*(C*ws.length)+3)+1 := by
    dsimp [plan,W]
    omega
  rw [he] at hRun
  exact ⟨z,out,hRun,hRows,hLen,hVal,hFrame,hL,hR⟩

theorem physical_prefix_walk_selected_move {C inputN n m w b : ℕ} (L : RunningEdgeLayout C)
    (current candidate : Fin C) (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin inputN→Bool) (table : DensePrefix x w d)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readyRaw L.left left ws) (hNew : readyRaw L.right right ws)
    (hCurrOut : OutsideEdgeWork L current) (hCandOut : OutsideEdgeWork L candidate)
    (hOneOut : OutsideEdgeWork L L.one)
    (hCurr : value (column current ws)=left.val) (hCand : value (column candidate ws)=right.val)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun ((rawEdgeOracle L).thenCall (followVisitedEdge L current candidate))
      x 0 (origin+1) (origin+1+C*ws.length)
      (rawEdgeGlobalDebit C ws.length n m w b+1+(2*(4*(C*ws.length)+3)+1)) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      value (column current out)=(adjacencyStep (ordinalEdge d) left right).val ∧
      (∀ k,OutsideEdgeWork L k → k≠current → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  obtain ⟨z,hRun,mid,hRows,hLen,hVal,hFrame,hL,hR⟩ :=
    physical_prefix_edge_first L left right h d x table hProtect hEntryProtect hDisjoint hPrevL hPrevR hConst
      origin t ws hOld hNew hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr
  have hOne' : value (column L.one mid)=1 := (congrArg value (hFrame L.one hOneOut)).trans hO
  have hLR : z (origin+1+C*mid.length)=marker := by rw [hLen]; exact hR
  obtain ⟨u,out,hMove,hOut,hN,hCur,hKeep,hML,hMR⟩ :=
    follow_visited_edge_first L current candidate x origin z mid (ordinalEdge d left right)
      hVal hOne' hL hRows hLR
  rw [hLen] at hMove hN hMR
  refine ⟨u,out,(hRun.weaken_debit (raw_edge_debit_le L ws _ _)).then hMove,hOut,hN,?_,?_,hML,hMR⟩
  · rw [hCur]
    by_cases hEdge : ordinalEdge d left right=true
    · rw [if_pos hEdge,hFrame candidate hCandOut,hCand]
      simp [adjacencyStep,hEdge]
    · rw [if_neg hEdge,hFrame current hCurrOut,hCurr]
      simp [adjacencyStep,hEdge]
  · intro k hk hCurr
    exact (hKeep k hCurr).trans (hFrame k hk)

theorem physical_walk_selected_move {C n m w b : ℕ} (L : RunningEdgeLayout C)
    (current candidate : Fin C) (left right : Fin (vertexWidth n m b)) (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (hProtect : L.protect) (hEntryProtect : ∀ k∈L.entryLayout.sources,k∉Set.range L.e)
    (hDisjoint : Disjoint (Set.range L.left) (Set.range L.right))
    (hPrevL : L.prev∉Set.range L.left) (hPrevR : L.prev∉Set.range L.right)
    (hConst : ∀ k∈L.callerConsts,k∉Set.range L.left ∧ k∉Set.range L.right ∧ k≠L.prev)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hOld : readyRaw L.left left ws) (hNew : readyRaw L.right right ws)
    (hCurrOut : OutsideEdgeWork L current) (hCandOut : OutsideEdgeWork L candidate)
    (hOneOut : OutsideEdgeWork L L.one)
    (hCurr : value (column current ws)=left.val) (hCand : value (column candidate ws)=right.val)
    (hZ : value (column L.zero ws)=0) (hO : value (column L.one ws)=1) (hT : value (column L.two ws)=2)
    (hF : value (column L.full ws)=b) (hWidth : value (column L.width ws)=w)
    (hAlphabet : value (column L.alphabet ws)=m) (hStride : value (column L.stride ws)=m*w)
    (hWpos : 0<w) (hFit : w<ws.length) (hCap : n*(m*w)<2^ws.length)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun ((rawEdgeOracle L).thenCall (followVisitedEdge L current candidate))
      (raw h d) 0 (origin+1) (origin+1+C*ws.length)
      (rawEdgeGlobalDebit C ws.length n m w b+1+(2*(4*(C*ws.length)+3)+1)) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      value (column current out)=(adjacencyStep (ordinalEdge d) left right).val ∧
      (∀ k,OutsideEdgeWork L k → k≠current → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  exact physical_prefix_walk_selected_move L current candidate left right h d (raw h d) (raw_dense_prefix h d) hProtect hEntryProtect hDisjoint hPrevL hPrevR hConst origin t ws hOld hNew hCurrOut hCandOut hOneOut hCurr hCand hZ hO hT hF hWidth hAlphabet hStride hWpos hFit hCap hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
