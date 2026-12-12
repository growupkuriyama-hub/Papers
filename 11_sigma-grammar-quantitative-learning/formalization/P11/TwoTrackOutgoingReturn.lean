import P11.TwoTrackOutgoingEdgeExact
import P11.TwoTrackAcceptReturn

/-! The mixed arc check can now return to a physical controller.
This lemma characterizes whether the return exists; the separate
state relation for repeated walks can refine the preserved tape. -/
namespace P11.Complexity.WorkTape.TwoTrack.Outgoing

open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)
open CommandLoop

def edgeReturnBlock : Block 2 1 where
  controls := 3*Q+1
  source := AcceptReturn.program (program D)
  returned p := if AcceptReturn.exit p then some 0 else none

@[simp] theorem edgeReturnBlock_exit : edgeReturnBlock.exit=AcceptReturn.exit := by
  funext p
  cases h : AcceptReturn.exit p <;> simp [Block.exit,edgeReturnBlock,h]

theorem outgoing_return_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s t row : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker) :
    let inp := Wide.graphInput A s t
    let start := mapConfig leftPC (mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape))
    (∃ w u, FirstExit edgeReturnBlock.source inp edgeReturnBlock.exit start w u ∧
      BoundedTrace edgeReturnBlock.source inp (b+1+C*ws.length) start w) ↔
      ∃ col : Fin N, A row col=true := by
  let inp := Wide.graphInput A s t
  let p := mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape)
  let k := b+1+C*ws.length
  have hn : p≠none := by simp [p,entry,mapConfig]
  have he := outgoing_edge_iff A s t row i b tape ws hz hr hd hcap hl hw hm
  dsimp only at he
  rw [bounded_compile_from_iff] at he
  change (∃ w u, FirstExit (AcceptReturn.program (program D)) inp edgeReturnBlock.exit
    (mapConfig leftPC p) w u ∧ BoundedTrace _ inp k (mapConfig leftPC p) w) ↔ _
  rw [edgeReturnBlock_exit]
  constructor
  · rintro ⟨w,u,h,hs⟩
    obtain ⟨z,a,v,rfl,_,hv,_,ha,ht⟩ := AcceptReturn.to_acceptance (program D) inp p u w hn h hs
    exact he.mp ⟨z++[a],ht,by rw [read_append,hv,read_cons,ha,read_nil]⟩
  · intro h
    obtain ⟨w,hs,ha⟩ := he.mpr h
    obtain ⟨z,a,_,v,_,_,_,_,hr,ht⟩ := AcceptReturn.from_acceptance (program D) inp p w hn hs ha
    exact ⟨z++[a],AcceptReturn.saved v,hr,ht⟩


/-- The caller receives exactly the chosen neighbour on the tape.
Other columns outside the four explicitly written indices survive.
The work head is at the left delimiter and the input head at the
examined bit, allowing the controller to start another step. -/
theorem returns_chosen_neighbour_costed {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hedge : A row col=true) :
    let inp := Wide.graphInput A s t
    let start := mapConfig leftPC (mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape))
    ∃ u ws' w, w.length≤ arcBoundaryCost (Wide.graphSize s t) ws.length+1 ∧ Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column candidate ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=tape p) ∧
      FirstExit edgeReturnBlock.source inp edgeReturnBlock.exit start w
        (some (some (AcceptReturn.returnPC,Wide.graphDataAt s t row col,b,u))) ∧
      BoundedTrace edgeReturnBlock.source inp (b+1+C*ws.length) start w := by
  obtain ⟨u,ws',w,hcost,hrows,hlen,hcol,hframe,houtside,hs,hread,ha⟩ :=
    reaches_arc_boundary_costed A s t row col i b tape ws hz hr hd hcap hl hw hm hedge
  have hn : arcBoundary s t row col b u≠none := by
    simp [arcBoundary,mapConfig,Wide.graphReadState]
  obtain ⟨hf,ht⟩ := AcceptReturn.at_accepting_boundary (program D) (Wide.graphInput A s t)
    _ _ w 0 hread hn ha hs
  exact ⟨u,ws',w++[0],by simp; omega,hrows,hlen,hcol,hframe,houtside,
    by simpa only [edgeReturnBlock_exit] using hf,ht⟩

theorem returns_chosen_neighbour {N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (Wide.graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (ws : List (Row C))
    (hz : value (column zero ws)=0) (hr : value (column rowSlot ws)=row.val)
    (hd : value (column dim ws)=N) (hcap : Wide.graphSize s t<2^ws.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) ws) (hm : tape (b+1+C*ws.length)=marker)
    (hedge : A row col=true) :
    let inp := Wide.graphInput A s t
    let start := mapConfig leftPC (mapConfig (pc (0 : Fin 3)) (entry 0 i (b+1) tape))
    ∃ u ws' w, Rows u (b+1) ws' ∧ ws'.length=ws.length ∧ value (column candidate ws')=col.val ∧
      (∀ p, p≠candidate → p≠scratch → p≠rowSlot → p≠probe → column p ws'=column p ws) ∧
      (∀ p, p≤b ∨ b+C*ws.length<p → u p=tape p) ∧
      FirstExit edgeReturnBlock.source inp edgeReturnBlock.exit start w
        (some (some (AcceptReturn.returnPC,Wide.graphDataAt s t row col,b,u))) ∧
      BoundedTrace edgeReturnBlock.source inp (b+1+C*ws.length) start w := by
  obtain ⟨u,vs,w,_,hu,hlen,hcol,hc,hf,hr,hs⟩ :=
    returns_chosen_neighbour_costed A s t row col i b tape ws hz hr hd hcap hl hw hm hedge
  exact ⟨u,vs,w,hu,hlen,hcol,hc,hf,hr,hs⟩

end P11.Complexity.WorkTape.TwoTrack.Outgoing
