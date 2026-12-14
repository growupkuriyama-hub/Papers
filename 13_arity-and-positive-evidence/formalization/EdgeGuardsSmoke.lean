import P13.PhysicalEdgeGuards

open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter

namespace EdgeGuardsRegression

private def plan : List (RegisterTest 3) := [(0,1,true),(1,2,false)]
private def guardSource := drive (guardDriver 0 plan)
private def input : Fin 0→Bool := Fin.elim0

private def tape (vals : Fin 3→ℕ) (p : ℕ) : Symbol :=
  if p=0 ∨ p=10 then marker
  else if hp : p<10 then payload ((vals ⟨(p-1)%3,by omega⟩).testBit ((p-1)/3))
  else blank

private def ctrl {q n : ℕ} : UnboundedState q n→Option (Fin q)
  | some (some (pc,_,_,_)) => some pc
  | _ => none

private def replay (stop : Option (Fin (controlSize (4*Wide.size 3)))) :
    ℕ→UnboundedState (controlSize (4*Wide.size 3)) 0→
      UnboundedState (controlSize (4*Wide.size 3)) 0
  | 0,p => p
  | k+1,p => if ctrl p=stop then p else replay stop k (unboundedStep (compile guardSource) input p 0)

private def physical (values : Fin 3→ℕ) (wanted : Bool) : Bool :=
  let D := guardDriver 0 plan
  let t := tape values
  let endPC := ctrl (encode (driveStart D (guardReturn plan wanted) (n:=0) 0 1 t))
  let startPC := encode (driveStart D 0 (n:=0) 0 1 t)
  match replay endPC 600 startPC with
  | some (some (pc,i,j,w)) =>
    some pc==endPC && i.val==0 && j==2 &&
      (List.range 22).all (fun k => w k == (pack t) k)
  | _ => false

#guard physical ![3,3,0] true
#guard physical ![3,4,0] false
#guard physical ![3,3,3] false
#guard !(physical ![3,3,0] false)

private def d (p : Fin 3) (a : Fin 2) : Fin 3 := ⟨(p.val+a.val+1)%3,by omega⟩
private def ticket : Ticket (Fin 3) (Fin 2) := ((0,1),2,0,1)
private def checkEdge (u v : Vertex (Fin 3) (Fin 2) 2) : Bool := evaluateEdgeJob d (guardedEdgeJob u v)

#guard checkEdge start (running 0 ticket (1,2) 2)
#guard !(checkEdge start (running 0 ticket (1,2) 1))
#guard checkEdge (running 1 ticket (0,1) 2) (running 1 ticket (2,0) 1)
#guard !(checkEdge (running 1 ticket (0,1) 0) (running 1 ticket (2,0) 0))
#guard checkEdge (running 0 ticket (0,1) 2) (running 1 ticket (2,0) 2)
#guard checkEdge (running 1 ticket (0,1) 2) (running 2 ticket (0,1) 2)
#guard checkEdge (running 2 ticket (2,2) 2) accept
#guard !(checkEdge (running 2 ticket (2,1) 2) accept)

#check @physical_field_guard_first
#check @guarded_ordinal_edge_exact
#check @edge_job_debit

end EdgeGuardsRegression
