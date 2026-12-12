import P11.TransitionConfigurationTable

namespace P11.FixedTyping.LabelledGraph.Stream.Config.Smoke

open Relation

private def d (p : Fin 2) (a : Fin 3) : Fin 2 := if a=2 then 0 else p
private def t : Ticket (Fin 2) (Fin 3) := ((0,1),0,0,1)
private def initial : Vertex (Fin 2) (Fin 3) 3 := running 0 t (0,1) (full 3)
private def short : Vertex (Fin 2) (Fin 3) 3 := running 0 t (0,1) ⟨2,by decide⟩
private def wrongPhase : Vertex (Fin 2) (Fin 3) 3 := running 2 t (0,1) (full 3)

example : enabled d [0,1,2] start initial = true := by native_decide
example : enabled d [0,1,2] initial short = true := by native_decide
example : enabled d [0,1,2] short initial = false := by native_decide
example : enabled d [0,1,2] initial wrongPhase = false := by native_decide
example : enabled d [0,1,2] initial accept = false := by native_decide

example : ReflTransGen (Edge d 3) start accept := by
  apply (accepts_iff_stream d 3).mpr
  refine ⟨(0,1),by decide,0,0,1,by decide,?_,?_,?_⟩
  · exact .stop _
  · exact .stop _
  · exact .move 2 (.stop _)

end P11.FixedTyping.LabelledGraph.Stream.Config.Smoke
