import P11.TwoTrackGraphCountingInterface

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape.TwoTrack.Wide

private def edge (p q : Fin 3) : Bool :=
  (p.val==0 && q.val==1) || (p.val==1 && q.val==2)

example : graphDelta edge 2 0=2 := by native_decide
example : graphArc edge 2 2=true := by native_decide
example : graphArc edge 2 0=false := by native_decide
example : Reach (graphDelta edge) 0 2 := ⟨[1,2],by native_decide⟩

private theorem stuck (p : Fin 3) (as : List (Fin 3)) (hp : p=2) :
    read (graphDelta edge) p as=2 := by
  induction as generalizing p with
  | nil => exact hp
  | cons a as ih =>
    rw [read_cons]
    apply ih
    subst p
    simp [graphDelta,edge]

example :
    P11.Complexity.IndexedMachine.Run
      (Stream.Machine.nonreachCode (graphDelta edge) (Stream.Machine.ordinalVertex (2 : Fin 3))
        (2 : Fin 3) 0 3 2 (graphArc edge)) (.inl (.inl (2,0,1))) () := by
  apply (encoded_graph_counting_iff edge 2 0).mpr
  intro h
  obtain ⟨as,ha⟩ := (graphDelta_reach_iff edge 2 0).mpr h
  rw [stuck 2 as rfl] at ha
  contradiction
