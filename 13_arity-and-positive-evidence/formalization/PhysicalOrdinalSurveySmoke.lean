import P13.PhysicalCounting.OrdinalSurveyCountExact

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

namespace OrdinalSurveyRegression

private def leftLayout : Fin 14↪Fin 67 :=
  ⟨fun k => ⟨k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (congrArg (fun k : Fin 67 => k.val) he)⟩

private def rightLayout : Fin 14↪Fin 67 :=
  ⟨fun k => ⟨14+k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 67 => k.val) he; dsimp at hh; omega)⟩

private def workLayout : Fin CellWorkSize↪Fin 67 :=
  ⟨fun k => ⟨28+k.val,by have H := k.isLt; change k.val<16 at H; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 67 => k.val) he; dsimp at hh; omega)⟩

private def edge : RunningEdgeLayout 67 :=
  ⟨workLayout,leftLayout,rightLayout,44,45,46,47,48,49,50,51,52⟩

private def L : OracleWalkLayout 67 :=
  ⟨edge,⟨44,45,54,50,45,55⟩,⟨44,45,54,50,45,56⟩,60,55,56,57,58,59⟩

private def S : OrdinalSurveyLayout 67 := ⟨L,62,63,64,65,66⟩
private def prog := CommandLoop.program (ordinalSurveyDriver S)
private def input : Fin 1→Bool :=
  raw (w:=1) (by decide) (fun (_ : Fin 1) (_ : Fin 1) => 0)

private def cell (p f g j : ℕ) : ℕ :=
  match j with
  | 45 | 49 | 50 | 51 | 54 => 1
  | 46 => 2
  | 62 => p
  | 64 => f
  | 66 => g
  | 60 => 5
  | 61 => 7
  | _ => 0

private def fixture (p f g q : ℕ) : Symbol :=
  if q=0 ∨ q=202 then marker
  else if q<202 then payload ((cell p f g ((q-1)%67)).testBit ((q-1)/67))
  else blank

private def flatten {q : ℕ} (p : UnboundedState q 1) : UnboundedState q 1 :=
  match p with
  | some (some (pc,i,j,t)) =>
    let a := (List.range 406).toArray.map t
    some (some (pc,i,j,fun k => a[k]?.getD false))
  | _ => p

private def run (p : UnboundedState (controlSize (8*S.control)) 1) (pick : Fin 2) (fuel : ℕ) : Option Bool :=
  match p,fuel with
  | none,_ => some true
  | some none,_ => some false
  | _,0 => none
  | some (some (_,_,j,_)),k+1 =>
    if j>405 then none
    else
      let z := unboundedStep (compile prog) input p pick
      run (if k%128=0 then flatten z else z) pick k

private def verdict (source rem expected : ℕ) (pick : Fin 2) : Option Bool :=
  let t := fixture source rem expected
  let s := encode (alignedAt prog.initial (n:=1) 0 1 t)
  run s pick 25000

-- The only candidate is vertex zero; at depth zero it is reachable
-- precisely from itself. All three branches use the physical survey.
#guard verdict 0 1 0 0 == some true
#guard verdict 0 1 1 1 == some true
#guard verdict 2 1 1 1 == some false

end OrdinalSurveyRegression
