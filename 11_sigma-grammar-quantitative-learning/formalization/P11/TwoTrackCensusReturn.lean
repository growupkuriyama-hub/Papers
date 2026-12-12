import P11.TwoTrackFlaggedSurvey
import P11.TwoTrackDispatcherBoundary

/-! The checked flagged survey now has an exact *returning*
interface. Its caller can inspect the literal preacceptance tape.
A separate invariant will identify the preserved caller registers
and let the outer round reuse that bank. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream Machine
open Counter (value)
open Wide (column)

theorem block_no_accept (q : Query) (p : Fin 4) : NoAccept (block q p).source := by
  unfold block
  by_cases h0 : p=0
  · rw [if_pos h0]
    exact return_only_no_accept _
  · rw [if_neg h0]
    by_cases h1 : p=1
    · rw [if_pos h1]
      exact return_only_no_accept _
    · rw [if_neg h1]
      by_cases h2 : p=2
      · rw [if_pos h2]
        exact return_only_no_accept _
      · rw [if_neg h2]
        exact return_only_no_accept _

theorem driver_no_accept (q : Query) (want : Bool) (p : Fin 4) :
    NoAccept ((driver q want).cmd p) :=
  pad_preserves_no_accept _ _ (block_no_accept q p)

def returning (q : Query) (want : Bool) : Source (4*ctl q+1) 2 :=
  AcceptReturn.program (program (driver q want))

def returningStart {n : ℕ} (q : Query) (want : Bool) (p : Fin 4)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config (4*ctl q+1) n :=
  mapConfig leftPC (mapConfig (pc p) (start q want p i b t))

/-- Every physical return reflects a real final dispatcher boundary. -/
theorem returning_boundary_iff {n k : ℕ} (q : Query) (want : Bool) (inp : Fin n → Bool)
    (p : Fin 4) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (y : Config (4*ctl q+1) n) :
    (∃ w, FirstExit (returning q want) inp AcceptReturn.exit (returningStart q want p i b t) w y ∧
      BoundedTrace (returning q want) inp k (returningStart q want p i b t) w) ↔
    ∃ z, BoundaryRun (driver q want) inp k p (start q want p i b t) z ∧ y=AcceptReturn.saved z :=
  returned_boundary_iff (driver q want) inp (driver_no_accept q want) p _ (by simp [start]) y

def PreparedReturns {N b W : ℕ} (q : Query) (want : Bool) (A : Fin N → Fin N → Bool)
    (s z : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) : Prop :=
  let inp := Wide.graphInput (Wide.graphArc A) s z
  ∃ w y, FirstExit (returning q want) inp AcceptReturn.exit (returningStart q want 0 i b B.tape) w y ∧
    BoundedTrace (returning q want) inp (2*(b+1+C*W)+1) (returningStart q want 0 i b B.tape) w

theorem prepared_return_iff_accepts {N b W : ℕ} (q : Query) (want : Bool) (A : Fin N → Fin N → Bool)
    (s z : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) :
    PreparedReturns q want A s z i B ↔ PreparedAccepts q want A s z i B := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let D := driver q want
  let k := 2*(b+1+C*W)+1
  let x := mapConfig (pc (0 : Fin 4)) (start q want 0 i b B.tape)
  have hx : x≠none := by simp [x,start,mapConfig]
  change (∃ w y, FirstExit (returning q want) inp AcceptReturn.exit (mapConfig leftPC x) w y ∧
      BoundedTrace (returning q want) inp k (mapConfig leftPC x) w) ↔ _
  unfold PreparedAccepts
  rw [bounded_compile_from_iff]
  constructor
  · rintro ⟨w,y,hy,hs⟩
    obtain ⟨a,d,u,_,_,hr,_,ha,hb⟩ := AcceptReturn.to_acceptance (program D) inp x y w hx hy hs
    exact ⟨w,hb,by rwa [show w=a++[d] by assumption,read_append,hr,read_cons,read_nil]⟩
  · rintro ⟨w,hs,ha⟩
    obtain ⟨v,d,_,y,_,_,_,_,hf,hb⟩ := AcceptReturn.from_acceptance (program D) inp x w hx hs ha
    exact ⟨v++[d],AcceptReturn.saved y,hf,hb⟩

theorem prepared_return_edge_iff {N b W : ℕ} (want : Bool) (A : Fin N → Fin N → Bool)
    (s z source query : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=query.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    (hm : value (column indexSlot B.rows)=N) (hc : value (column countSlot B.rows)=0)
    (hf : B.found=false) :
    PreparedReturns .edge want A s z i B ↔
      (want=true ↔ Walk (Wide.graphDelta A) query (depth+1) source) :=
  (prepared_return_iff_accepts .edge want A s z i B).trans
    (prepared_edge_iff want A s z source query depth i B hcap hW hs hd hy hp hm hc hf)

theorem prepared_return_target_absent_iff {N b W : ℕ} (A : Fin N → Fin N → Bool)
    (s z source target : Fin N) (depth : ℕ) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hs : value (column sourceSlot B.rows)=source.val) (hd : value (column depthSlot B.rows)=depth)
    (hy : value (column querySlot B.rows)=target.val)
    (hp : value (column priorSlot B.rows)=(layer (Wide.graphDelta A) source depth).card)
    (hm : value (column indexSlot B.rows)=N) (hc : value (column countSlot B.rows)=0)
    (hf : B.found=false) :
    PreparedReturns .target false A s z i B ↔ ¬ Walk (Wide.graphDelta A) target depth source :=
  (prepared_return_iff_accepts .target false A s z i B).trans
    (prepared_target_absent_iff A s z source target depth i B hcap hW hs hd hy hp hm hc hf)

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
