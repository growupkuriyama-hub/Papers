import P11.CFGDirectRepresentative

namespace P11.FixedTyping.DirectSliceSmoke

open BinaryCFG AlignedBlocks FreeMonoid

private def G : BinaryCFG Unit Bool where
  initial := Set.univ
  terminal _ _ := True
  single _ _ := False
  pair _ _ _ := True

private def atom (a : Bool) : G.Parse () := .leaf (a:=a) trivial
private def join (u v : G.Parse ()) : G.Parse () := .fork trivial u v
private def raw : G.Parse () := join (join (atom false) (atom true)) (atom false)
private def block : Block Bool 2 := ⟨[false,true],rfl⟩

-- The remainder is the entire literal suffix. The run may finish in
-- suffix mode, although its marked occurrence first emitted a block.
example : ∃ (t : State 2 ([] : List Bool) [false])
    (h : (sliceGrammar G 2 [] [false]).Reach ((),emptyBuffer 2 [] [false] (by decide),t)),
    ∃ p : (trimReach (sliceGrammar G 2 [] [false])).Parse
      ⟨((),emptyBuffer 2 [] [false] (by decide),t),h⟩, p.yield=[block] :=
  aligned_focus_with_remainder (G:=G) (X:=()) (Y:=()) (by decide)
    [] [false] [false] [] [block] [] .hole raw rfl rfl rfl (by decide) (by decide) (by trivial)

-- In the other case the remainder is stored, not discarded: the
-- outer right sibling and the remainder together produce a second block.
example : ∃ (t : State 2 ([] : List Bool) [])
    (h : (sliceGrammar G 2 [] []).Reach ((),emptyBuffer 2 [] [] (by decide),t)),
    ∃ p : (trimReach (sliceGrammar G 2 [] [])).Parse
      ⟨((),emptyBuffer 2 [] [] (by decide),t),h⟩, p.yield=[block] :=
  aligned_focus_with_remainder (G:=G) (X:=()) (Y:=()) (by decide)
    [] [] [false] [] [block] [block] (.left trivial .hole (atom true))
    raw rfl rfl rfl (by decide) (by decide) (by trivial)

example : Runs ([] : List Bool) [] 2 (.body []) [false] [] (.body [false]) :=
  LetterTransducer.Run.cons (F := loose 2 ([] : List Bool) []) (Step.load [] false (by decide)) (.nil _)

example : Runs ([] : List Bool) [false] 2 (.body []) [false] [] (.suffix []) :=
  LetterTransducer.Run.cons (F := loose 2 ([] : List Bool) [false]) (Step.switch false [] rfl) (.nil _)

end P11.FixedTyping.DirectSliceSmoke
