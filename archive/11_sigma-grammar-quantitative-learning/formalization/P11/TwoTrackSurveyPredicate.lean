import P11.TwoTrackSurveyArithmetic

/-! Two tested predicates for a census inclusion. Both modes expose
the same return protocol: the observed Boolean is a finite-control
label, the head is at the odd delimiter, and every caller register
is retained. Edge mode reads the normalized matrix in the input;
target mode uses a comparison of the two live ordinals. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (column)

inductive Query
  | edge
  | target

def Query.observe {N : ℕ} : Query → (Fin N → Fin N → Bool) → Fin N → Fin N → Bool
  | .edge,A,x,y => Wide.graphArc A x y
  | .target,_,x,y => x==y

def eqQueryBlock : Block 2 2 where
  controls := Wide.size slots
  source := compareQuery.macro
  returned p := (Wide.doneFlag (C:=slots) p).map (fun f => flagLabel (!f))

def edgeQueryBlock : Block 2 2 where
  controls := surveyEdgeSize
  source := surveyEdge
  returned p := match finSumFinEquiv.symm p with
    | .inl _ => none
    | .inr v => surveyArcBlock.returned v

def Query.block : Query → Block 2 2
  | .edge => edgeQueryBlock
  | .target => eqQueryBlock

theorem eqQueryBlock_exit : eqQueryBlock.exit=Wide.exit (C:=slots) := by
  funext p
  cases h : Wide.doneFlag (C:=slots) p <;> simp [Block.exit,eqQueryBlock,Wide.exit,h]

theorem edgeQueryBlock_exit : edgeQueryBlock.exit=surveyEdgeExit := by
  funext p
  simp only [Block.exit,edgeQueryBlock,surveyEdgeExit,finalExit]
  cases h : finSumFinEquiv.symm p <;> rfl

def Query.start {n : ℕ} (q : Query) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config q.block.controls n :=
  some (some ((q.block.source).initial,i,2*(b+1),t))

theorem edgeQueryBlock_start {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Query.start .edge i b t=surveyEdgeStart i b t := rfl

theorem eqQueryBlock_start {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Query.start .target i b t=censusArithStart compareQuery i b t := rfl

def Query.resultPC : (q : Query) → Bool → Fin q.block.controls
  | .edge,f => rightPC (Wide.graphReadPC (C:=slots) f)
  | .target,f => (Wide.codec slots).symm (Wide.done (!f))

def Query.resultInput {N : ℕ} (q : Query) (s z x y : Fin N) (i : Fin (Wide.graphSize s z+2)) :
    Fin (Wide.graphSize s z+2) :=
  match q with
  | .edge => Wide.graphDataAt s z x y
  | .target => i

def Query.result {N : ℕ} (q : Query) (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config q.block.controls (Wide.graphSize s z) :=
  some (some (q.resultPC (q.observe A x y),q.resultInput s z x y i,2*b+1,t))

theorem query_label (q : Query) (f : Bool) :
    q.block.returned (q.resultPC f) = some (flagLabel f) := by
  cases q
  · change edgeQueryBlock.returned (rightPC (Wide.graphReadPC (C:=slots) f))=_
    simp [edgeQueryBlock,rightPC,surveyArcBlock,graphBlock_return]
  · change eqQueryBlock.returned ((Wide.codec slots).symm (Wide.done (!f)))=_
    cases f <;> rfl

def Query.cost : Query → ℕ → ℕ → ℕ
  | .edge,n,W => surveyEdgeCost n W
  | .target,_,W => 4*(slots*W)+3

/-- Both modes provide exact physical execution to a reusable
first-return site with the same flag and frame convention. -/
theorem query_replay {N b W : ℕ} (q : Query) (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤q.cost (Wide.graphSize s z) W ∧
      FirstExit q.block.source inp q.block.exit (q.start i b B.tape) w
        (q.result A s z x y i b V.tape) ∧
      BoundedTrace q.block.source inp (2*(b+1+C*W)) (q.start i b B.tape) w ∧
      (∀ p, column (od p) V.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  cases q
  · obtain ⟨w,V,hl,hf,hs,hc⟩ := survey_edge_replay (Wide.graphArc A) s z x y i B hcap hx hy
    refine ⟨w,V,hl,?_,hs,fun p => hc _ (odd_even_disjoint p _) (odd_even_disjoint p _)⟩
    rw [show Query.edge.block.exit=surveyEdgeExit from edgeQueryBlock_exit]
    exact hf
  · obtain ⟨w,V,hl,hf,hs,hc⟩ := census_equality_replay inp i B x y hx hy
    refine ⟨w,V,hl,?_,hs,fun p => hc _⟩
    rw [show Query.target.block.exit=Wide.exit (C:=slots) from eqQueryBlock_exit]
    exact hf

theorem query_blind {n : ℕ} (q : Query) (inp : Fin n → Bool) (c : Config q.block.controls n)
    (a d : Fin 2) : step q.block.source inp c a=step q.block.source inp c d := by
  cases q
  · exact survey_edge_blind inp c a d
  · exact census_arithmetic_blind inp compareQuery c a d

theorem query_first_return {N b W : ℕ} (q : Query) (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val)
    {w : List (Fin 2)} {p : Config q.block.controls (Wide.graphSize s z)}
    (h : FirstExit q.block.source (Wide.graphInput (Wide.graphArc A) s z) q.block.exit
      (q.start i b B.tape) w p) :
    ∃ V : Bank N b W, p=q.result A s z x y i b V.tape ∧
      (∀ p, column (od p) V.rows=column (od p) B.rows) := by
  obtain ⟨_,V,_,ht,_,hc⟩ := query_replay q A s z x y i B hcap hx hy
  exact ⟨V,h.same_result (query_blind q _) ht,hc⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
