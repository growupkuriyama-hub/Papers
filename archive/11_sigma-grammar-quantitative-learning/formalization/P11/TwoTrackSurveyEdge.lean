import P11.TwoTrackOrdinalSurvey

/-! The scan's adjacency predicate on a literal binary input. The
selected ordinal and the queried vertex remain in the odd bank. The
only cells used for address arithmetic are the two even scratch
columns. The final output is a flag in finite control. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

def stageRow (ws : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy indexSlot (ev rowSlot) false ws).2

def edgeRows (ws : List (Row slots)) : List (Row slots) :=
  (Wide.evaluate .copy querySlot (ev probe) false (stageRow ws)).2

@[simp] theorem edgeRows_width (ws : List (Row slots)) : (edgeRows ws).length=ws.length := by
  simp [edgeRows,stageRow]

theorem edgeRows_keeps (ws : List (Row slots)) (p : Fin slots) (h₁ : p≠ev rowSlot)
    (h₂ : p≠ev probe) : column p (edgeRows ws)=column p ws := by
  rw [edgeRows, Wide.other_column .copy querySlot _ p false _ h₂,
    stageRow, Wide.other_column .copy indexSlot _ p false _ h₁]

theorem edgeRows_row (ws : List (Row slots)) :
    column (ev rowSlot) (edgeRows ws)=column indexSlot ws := by
  rw [edgeRows,Wide.other_column .copy querySlot _ (ev rowSlot) false _ (by decide),
    stageRow,Wide.copy_destination]

theorem edgeRows_col (ws : List (Row slots)) :
    column (ev probe) (edgeRows ws)=column querySlot ws := by
  rw [edgeRows,Wide.copy_destination,stageRow,
    Wide.other_column .copy indexSlot _ querySlot false _ (by decide)]

def edgeSetup : Wide.Driver slots 3 1 where
  entry := 0
  cmd p := if p=0 then ⟨.copy,indexSlot,ev rowSlot,false⟩ else ⟨.copy,querySlot,ev probe,false⟩
  branch p _ _ _ := .next (p+1) .stay

def edgeSetupExit (p : Fin 3) : Bool := p==2

theorem edge_setup_replay {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ → Symbol) (rs : List (Row slots)) (hl : t j=marker) (hr : Rows t (j+1) rs)
    (hm : t (j+1+slots*rs.length)=marker) :
    ∃ w u, w.length≤2*(4*(slots*rs.length)+3) ∧
      FirstExit (Wide.drive edgeSetup) input (Wide.nodeExit edgeSetupExit)
        (Wide.driveStart edgeSetup 0 i (j+1) t) w (Wide.driveStart edgeSetup 2 i (j+1) u) ∧
      BoundedTrace (Wide.drive edgeSetup) input (j+1+slots*rs.length)
        (Wide.driveStart edgeSetup 0 i (j+1) t) w ∧
      Rows u (j+1) (edgeRows rs) ∧
      (∀ p, p≤j ∨ j+slots*rs.length<p → u p=t p) := by
  have h0 : Wide.nextLive edgeSetup input ⟨0,i,rs⟩ 0=some ⟨1,i,stageRow rs⟩ := rfl
  have h1 : Wide.nextLive edgeSetup input ⟨1,i,stageRow rs⟩ 0=some ⟨2,i,edgeRows rs⟩ := rfl
  have h : Wide.Until edgeSetup input edgeSetupExit ⟨0,i,rs⟩ [0,0] ⟨2,i,edgeRows rs⟩ :=
    .more rfl h0 (.more rfl h1 (.done rfl))
  obtain ⟨w,u,hl',hs,he,hrows,hframe⟩ := h.replay j t hl hr hm
  exact ⟨w,u,hl',he,hs,hrows,hframe⟩

def surveyArcBlock : Block 2 2 := graphBlock (ev zero) (ev rowSlot) (ev dim) (ev probe)
abbrev surveyEdgeSetupSize := 3*Wide.size slots
abbrev surveyEdgeSize := surveyEdgeSetupSize + Wide.graphLookupSize slots

def surveyEdge : Source surveyEdgeSize 2 :=
  link (singleChoice (Wide.drive edgeSetup) 2) surveyArcBlock.source (Wide.nodeExit edgeSetupExit)
    (fun _ => surveyArcBlock.source.initial)

def surveyEdgeExit : Fin surveyEdgeSize → Bool := finalExit surveyArcBlock.exit

def surveyEdgeStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config surveyEdgeSize n :=
  mapConfig leftPC (Wide.driveStart edgeSetup 0 i (2*(b+1)) t)

def surveyEdgeResult {n : ℕ} (flag : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config surveyEdgeSize n :=
  mapConfig rightPC (Wide.graphReadState (C:=slots) flag i (2*b+1) t)

private theorem survey_edge_setup_handoff {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin surveyEdgeSetupSize) => surveyArcBlock.source.initial)
      (Wide.driveStart edgeSetup 2 i (2*(b+1)) t) =
    mapConfig leftPC (Wide.originStart (F:=3) i (2*(b+1)) t) := rfl

def surveyEdgeCost (n W : ℕ) :=
  2*(4*(slots*W)+3)+1+2*n+6+(3*n+1)*(4*(slots*W)+3)

/-- Read the outgoing arc from the selected ordinal to the query
ordinal, with prefix space and explicit polynomial execution time.
The input contains the adjacency matrix; this is not an oracle. -/
theorem survey_edge_replay {N b W : ℕ} (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W)
    (hx : value (column indexSlot B.rows)=x.val)
    (hy : value (column querySlot B.rows)=y.val) :
    let inp := Wide.graphInput A s z
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤surveyEdgeCost (Wide.graphSize s z) W ∧
      FirstExit surveyEdge inp surveyEdgeExit (surveyEdgeStart i b B.tape) w
        (surveyEdgeResult (A x y) (Wide.graphDataAt s z x y) b V.tape) ∧
      BoundedTrace surveyEdge inp (2*(b+1+C*W)) (surveyEdgeStart i b B.tape) w ∧
      (∀ p, p≠ev rowSlot → p≠ev probe → column p V.rows=column p B.rows) := by
  let inp := Wide.graphInput A s z
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (L : ℕ) : 2*b+1+1+slots*L=2*(b+1+C*L) := by
    change 2*b+1+1+(2*C)*L=2*(b+1+C*L)
    ring
  obtain ⟨w,u,hcost,hfirst,hbound,hrows,hframe⟩ := edge_setup_replay inp i (2*b+1) B.tape B.rows
    B.leftPartner (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  let ws := edgeRows B.rows
  have hl : ws.length=W := (edgeRows_width _).trans B.width
  have hcols (p : Fin slots) (h₁ : p≠ev rowSlot) (h₂ : p≠ev probe) :
      column p ws=column p B.rows := edgeRows_keeps _ p h₁ h₂
  have hsz : value (column (ev dim) ws)=N := by rw [hcols _ (by decide) (by decide),B.dimension]
  have hzero : value (column (ev zero) ws)=0 := by rw [hcols _ (by decide) (by decide),B.zeroed]
  have hleft : u (2*b+1)=marker := (hframe _ (.inl le_rfl)).trans B.leftPartner
  have hright : u (2*b+1+1+slots*ws.length)=marker := by
    rw [hl,←B.width,hframe _ (.inr (by omega)),hend]
    exact B.right
  obtain ⟨a,v,ws',hcost',hf,hs,hv,hl',hkeep,houtside⟩ :=
    graphBlock_replay (ev zero) (ev rowSlot) (ev dim) (ev probe)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      A s z x y i (2*b+1) u ws hzero (by rw [edgeRows_row,hx]) hsz (by rw [edgeRows_col,hy])
      (by rwa [hl]) hleft hrows hright
  rw [hend,B.width,hpos] at hbound
  rw [hend,hl,hpos] at hs
  rw [hpos] at hfirst hf hv
  obtain ⟨hfirst',hbound'⟩ := hfirst.singleChoice hbound (0 : Fin 2)
  let f : Fin surveyEdgeSetupSize → Fin (Wide.graphLookupSize slots) := fun _ => surveyArcBlock.source.initial
  have he : resumeConfig f (Wide.driveStart edgeSetup 2 i (2*(b+1)) u)=
      mapConfig leftPC (Wide.originStart (F:=3) i (2*(b+1)) u) := survey_edge_setup_handoff i b u
  change FirstExit surveyArcBlock.source inp surveyArcBlock.exit
    (mapConfig leftPC (Wide.originStart (F:=3) i (2*(b+1)) u)) a _ at hf
  change BoundedTrace surveyArcBlock.source inp _ (mapConfig leftPC (Wide.originStart (F:=3) i (2*(b+1)) u)) a at hs
  rw [←he] at hf hs
  obtain ⟨hret,htrace⟩ := hfirst'.sequential (singleChoice (Wide.drive edgeSetup) 2)
    surveyArcBlock.source (Wide.nodeExit edgeSetupExit) surveyArcBlock.exit f inp 0 hf hbound' hs
  have hwidth : ws'.length=W := hl'.trans hl
  rw [hl] at houtside
  have hpersist (p : Fin slots) (h₁ : p≠ev rowSlot) (h₂ : p≠ev probe) :
      column p ws'=column p B.rows := (hkeep p h₁ h₂).trans (hcols p h₁ h₂)
  let V : Bank N b W := by
    refine ⟨v,ws',hwidth,?_,?_,hv,?_,?_,?_⟩
    · rw [houtside _ (.inl (by omega)),hframe _ (.inl (by omega))]; exact B.left
    · rw [houtside _ (.inl le_rfl),hleft]
    · rw [hwidth]
      have hV : 2*b+1+slots*W<2*(b+1+C*W) := by
        rw [←hend]
        omega
      have hB : 2*b+1+slots*B.rows.length<2*(b+1+C*W) := by rwa [B.width]
      rw [houtside _ (.inr hV),hframe _ (.inr hB)]
      simpa only [B.width] using B.right
    · rw [hpersist _ (by decide) (by decide),B.zeroed]
    · rw [hpersist _ (by decide) (by decide),B.dimension]
  refine ⟨List.replicate w.length 0++0::a,V,?_,hret,htrace,hpersist⟩
  rw [B.width] at hcost
  rw [hl] at hcost'
  have hi := i.isLt
  have hprefix : Wide.graphPrefix s z ≤ Wide.graphSize s z := Nat.le_add_right _ _
  have hn : N≤Wide.graphSize s z := by unfold Wide.graphSize Wide.graphPrefix; omega
  have hx' := x.isLt
  have hoff : Wide.graphOffset x y<Wide.graphSize s z := by
    have h := (finProdFinEquiv (x,y)).isLt
    unfold Wide.graphSize Wide.graphOffset
    omega
  have hmul : (2*x.val+1)*(4*(slots*W)+3)+(Wide.graphOffset x y+1)*(4*(slots*W)+3) ≤
      (3*Wide.graphSize s z+1)*(4*(slots*W)+3) := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [List.length_append,List.length_replicate,List.length_cons,surveyEdgeCost]
  omega

theorem survey_edge_blind {n : ℕ} (inp : Fin n → Bool) (p : Config surveyEdgeSize n) (a d : Fin 2) :
    step surveyEdge inp p a=step surveyEdge inp p d := by
  rcases p with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,surveyEdge,link]
  cases h : finSumFinEquiv.symm p <;> rfl

/-- Every first return is the same verified observation of the input
bit, independent of any nondeterministic choices supplied by callers. -/
theorem survey_edge_first_return {N b W : ℕ} (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W)
    (hx : value (column indexSlot B.rows)=x.val)
    (hy : value (column querySlot B.rows)=y.val)
    {w : List (Fin 2)} {v : Config surveyEdgeSize (Wide.graphSize s z)}
    (h : FirstExit surveyEdge (Wide.graphInput A s z) surveyEdgeExit (surveyEdgeStart i b B.tape) w v) :
    ∃ V : Bank N b W,
      v=surveyEdgeResult (A x y) (Wide.graphDataAt s z x y) b V.tape ∧
      (∀ p, p≠ev rowSlot → p≠ev probe → column p V.rows=column p B.rows) := by
  obtain ⟨w',V,_,hr,_,hp⟩ := survey_edge_replay A s z x y i B hcap hx hy
  exact ⟨V,h.same_result (survey_edge_blind _) hr,hp⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
