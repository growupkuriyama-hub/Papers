import P13.PhysicalCounting.FlaggedSurveyProbe

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

namespace FlaggedSurveyRegression

private def leftLayout : Fin 14↪Fin 69 :=
  ⟨fun k => ⟨k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (congrArg (fun k : Fin 69 => k.val) he)⟩

private def rightLayout : Fin 14↪Fin 69 :=
  ⟨fun k => ⟨14+k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 69 => k.val) he; dsimp at hh; omega)⟩

private def workLayout : Fin CellWorkSize↪Fin 69 :=
  ⟨fun k => ⟨28+k.val,by have H := k.isLt; change k.val<16 at H; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 69 => k.val) he; dsimp at hh; omega)⟩

private def edge : RunningEdgeLayout 69 :=
  ⟨workLayout,leftLayout,rightLayout,44,45,46,47,48,49,50,51,52⟩

private def L : OracleWalkLayout 69 :=
  ⟨edge,⟨44,45,54,50,45,55⟩,⟨44,45,54,50,45,56⟩,60,55,56,57,58,59⟩

private def S : OrdinalSurveyLayout 69 := ⟨L,62,63,64,65,66⟩
private def Lf : FlaggedSurveyLayout 69 := ⟨S,67,68,.matchingVertex⟩
private def prog := returningFlaggedSurvey Lf
private def input : Fin 1→Bool :=
  raw (w:=1) (by decide) (fun (_ : Fin 1) (_ : Fin 1) => 0)

private def cell (target init j : ℕ) : ℕ :=
  match j with
  | 45 | 49 | 50 | 51 | 54 | 64 | 66 => 1
  | 46 => 2
  | 60 => 5
  | 61 => 7
  | 67 => target
  | 68 => init
  | _ => 0

private def fixture (target init q : ℕ) : Symbol :=
  if q=0 ∨ q=208 then marker
  else if q<208 then payload ((cell target init ((q-1)%69)).testBit ((q-1)/69))
  else blank

private def flatten (s : Config (12*Lf.control+1) 1) : Config (12*Lf.control+1) 1 :=
  match s with
  | some (some (pc,i,j,t)) =>
    let a := (List.range 209).toArray.map t
    some (some (pc,i,j,fun k => a[k]?.getD blank))
  | _ => s

private def run (s : Config (12*Lf.control+1) 1) (fuel : ℕ) : Option Bool :=
  match s,fuel with
  | some (some (pc,i,j,t)),k+1 =>
    if AcceptReturn.exit pc then
      if i.val=0 ∧ j=0 ∧ (t 62).2 ∧ (t 66).2 ∧ t 0=marker ∧ t 208=marker then
        some (t 69).2
      else none
    else
      let u := TwoTrack.step prog input s 1
      run (if k%128=0 then flatten u else u) k
  | _,_ => none

private def verdict (target init : ℕ) : Option Bool :=
  run (alignedAt prog.initial (n:=1) 0 1 (fixture target init)) 25000

#guard verdict 0 0 == some true
#guard verdict 1 0 == some false
#guard verdict 1 1 == some true
#guard surveyProbeTest .stutteringNeighbour (fun (_ _ : Fin 2) => false) 1 1
#guard !(surveyProbeTest .stutteringNeighbour (fun (_ _ : Fin 2) => false) 1 0)

end FlaggedSurveyRegression
