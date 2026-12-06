import P10.OccurrenceEmitter
open P10 P10.Reconstruction

abbrev testSignature : Signature := ⟨Fin 3, fun f => if f = 2 then 2 else 0⟩
def tip0 : Term testSignature := .node (0 : Fin 3) (fun i => Fin.elim0 i)
def tip1 : Term testSignature := .node (1 : Fin 3) (fun i => Fin.elim0 i)
def join (l r : Term testSignature) : Term testSignature :=
  .node (2 : Fin 3) (fun i => if i.val = 0 then l else r)

def testEmit := emitForest Fin.val [join tip0 (join tip0 tip1),tip1,tip1]

#guard testEmit.next == 7
#guard (testEmit.rows.reverse.map (·.symbol)) == [0,0,1,2,2,1,1]
#guard (testEmit.rows.reverse.map (·.children)) == [[],[],[],[1,2],[0,3],[],[]]
#guard testEmit.links == [⟨3,4,1⟩,⟨0,4,0⟩,⟨2,3,1⟩,⟨1,3,0⟩]

def testOut := runTreeLearnerChecked Fin.val [join tip0 (join tip0 tip1),tip1,tip1]
  (fun _ _ => 0) 2 4
#guard testOut.isSome
#guard (testOut.map (fun o => o.rules.length)) == some 7
#guard (testOut.map (fun o => o.starts.length)) == some 3

def testEmpty := runTreeLearnerChecked (S := testSignature) Fin.val [] (fun _ _ => 0) 2 4
#guard testEmpty.isSome
#guard (testEmpty.map (fun o => o.starts.length)) == some 0

-- The checked constructor also rejects an invalid raw link stream.
def duplicate := { testEmit with links := ⟨1,4,0⟩ :: testEmit.links }
#guard (toCheckedFlat duplicate 7).isNone
