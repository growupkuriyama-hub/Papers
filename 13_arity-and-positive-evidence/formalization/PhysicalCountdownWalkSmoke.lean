import P13.PhysicalCounting.OracleWalkReturnBank

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

namespace CountdownWalkRegression

private def leftLayout : Fin 14↪Fin 62 :=
  ⟨fun k => ⟨k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (congrArg (fun k : Fin 62 => k.val) he)⟩

private def rightLayout : Fin 14↪Fin 62 :=
  ⟨fun k => ⟨14+k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 62 => k.val) he; dsimp at hh; omega)⟩

private def workLayout : Fin CellWorkSize↪Fin 62 :=
  ⟨fun k => ⟨28+k.val,by have H := k.isLt; change k.val<16 at H; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 62 => k.val) he; dsimp at hh; omega)⟩

private def edge : RunningEdgeLayout 62 :=
  ⟨workLayout,leftLayout,rightLayout,44,45,46,47,48,49,50,51,52⟩

private def L : OracleWalkLayout 62 :=
  ⟨edge,⟨44,45,54,50,45,55⟩,⟨44,45,54,50,45,56⟩,60,55,56,57,58,59⟩

private def prog := CommandLoop.program (oracleWalkDriver L)
private def input : Fin 1→Bool :=
  raw (w:=1) (by decide) (fun (_ : Fin 1) (_ : Fin 1) => 0)

private def cell (p f g j : ℕ) : ℕ :=
  match j with
  | 45 | 49 | 50 | 51 | 54 => 1
  | 46 => 2
  | 55 => p
  | 58 => f
  | 59 => g
  | 60 => 5
  | 61 => 7
  | _ => 0

private def fixture (p f g q : ℕ) : Symbol :=
  if q=0 ∨ q=187 then marker
  else if q<187 then payload ((cell p f g ((q-1)%62)).testBit ((q-1)/62))
  else blank

private def flatten {q N : ℕ} (p : UnboundedState q N) : UnboundedState q N :=
  match p with
  | some (some (pc,i,j,t)) =>
    let a := (List.range 376).toArray.map t
    some (some (pc,i,j,fun k => a[k]?.getD false))
  | _ => p

private def run {N : ℕ} (x : Fin N→Bool)
    (p : UnboundedState (controlSize (4*L.control)) N) (fuel : ℕ) : Option Bool :=
  match p,fuel with
  | none,_ => some true
  | some none,_ => some false
  | _,0 => none
  | some (some (_,_,j,_)),k+1 =>
    if j>375 then none
    else
      let z := unboundedStep (compile prog) x p 0
      run x (if k%128=0 then flatten z else z) k

private def verdict (p f g : ℕ) : Option Bool :=
  let t := fixture p f g
  let s := encode (alignedAt prog.initial (n:=1) 0 1 t)
  run input s 10000

#guard verdict 2 0 2 == some true
#guard verdict 2 0 0 == some false
private def edgeBit := P11.FixedTyping.LabelledGraph.Stream.Config.ordinalEdge (b:=0) (fun (_ : Fin 1) (_ : Fin 1) => 0)
#guard (adjacencyStep edgeBit ⟨4,by decide⟩ ⟨0,by decide⟩).val == 0
#guard (adjacencyStep edgeBit ⟨2,by decide⟩ ⟨0,by decide⟩).val == 2
-- The payload is a single zero; a zero delimiter and a one now follow it.
private def prefixInput : Fin 3→Bool := fun i => decide (i.val=2)

private def prefixVerdict (p f g : ℕ) : Option Bool :=
  let t := fixture p f g
  let s := encode (alignedAt prog.initial (n:=3) 0 1 t)
  run prefixInput s 100000

#guard prefixVerdict 2 0 2 == some true
#guard prefixVerdict 2 0 0 == some false

#check @compiled_oracle_countdown_walk_on
#check @compiled_returning_walk_framed_on

#check @compiled_oracle_countdown_walk

private def runReturn (t : ℕ→Symbol) (p : Config (4*L.control+1) 1) (fuel : ℕ) :
    Option Bool :=
  match p,fuel with
  | none,_ => none
  | some none,_ => some false
  | some (some (pc,i,j,u)),k+1 =>
    if AcceptReturn.exit pc then
      some (i.val==0 && j==0 && (List.range 188).all (fun a => u a==t a))
    else runReturn t (TwoTrack.step (returningOracleWalk L) input p 0) k
  | _,0 => none

private def returnVerdict (g : ℕ) : Option Bool :=
  let t := fixture 2 0 g
  runReturn t (returningOracleWalkAt L 0 t) 5000

#guard returnVerdict 2 == some true
#guard returnVerdict 0 == some false
#check @compiled_returning_walk

end CountdownWalkRegression
