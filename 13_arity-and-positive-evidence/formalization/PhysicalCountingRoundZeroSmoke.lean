import P13.PhysicalCounting.CountingRoundExact

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

namespace RoundZeroRegression

private def leftLayout : Fin 14↪Fin 70 :=
  ⟨fun k => ⟨k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (congrArg (fun k : Fin 70 => k.val) he)⟩

private def rightLayout : Fin 14↪Fin 70 :=
  ⟨fun k => ⟨14+k.val,by have := k.isLt; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 70 => k.val) he; dsimp at hh; omega)⟩

private def workLayout : Fin CellWorkSize↪Fin 70 :=
  ⟨fun k => ⟨28+k.val,by have H := k.isLt; change k.val<16 at H; omega⟩,
    fun a b he => Fin.ext (by have hh := congrArg (fun k : Fin 70 => k.val) he; dsimp at hh; omega)⟩

private def edge : RunningEdgeLayout 70 :=
  ⟨workLayout,leftLayout,rightLayout,44,45,46,47,48,49,50,51,52⟩

private def L : OracleWalkLayout 70 :=
  ⟨edge,⟨44,45,54,50,45,55⟩,⟨44,45,54,50,45,56⟩,60,55,56,57,58,59⟩

private def S : OrdinalSurveyLayout 70 := ⟨L,62,63,64,65,66⟩
private def Lf : FlaggedSurveyLayout 70 := ⟨S,67,68,.matchingVertex⟩
private def R : CountingRoundLayout 70 := ⟨{Lf with mode := .stutteringNeighbour},69⟩
private def prog := returningCountingRound R
private def input : Fin 1→Bool :=
  raw (w:=1) (by decide) (fun (_ : Fin 1) (_ : Fin 1) => 0)

private def fixture (q : ℕ) : Symbol :=
  if q=0 ∨ q=211 then marker
  else if q<211 then
    let k := (q-1)%70
    let v := if k=69 then 3 else if k=62 then 5 else 0
    payload (v.testBit ((q-1)/70))
  else blank

private def run (s : Config (8*R.control+1) 1) (fuel : ℕ) : Option (ℕ×ℕ) :=
  match s,fuel with
  | some (some (pc,i,j,t)),k+1 =>
    if AcceptReturn.exit pc then
      if i.val=0 ∧ j=0 then
        some (value ((List.range 3).map (fun r => (t (70+70*r)).2)),
          value ((List.range 3).map (fun r => (t (63+70*r)).2)))
      else none
    else run (TwoTrack.step prog input s 0) k
  | _,_ => none

#guard run (alignedAt prog.initial (n:=1) 0 1 fixture) 2000 == some (3,5)
#check @physical_round_first_return_exact

end RoundZeroRegression
