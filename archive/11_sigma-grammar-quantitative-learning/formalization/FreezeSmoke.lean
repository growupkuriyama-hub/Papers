import P11.FreezeProfile

open P11.GroundTrees P11.GroundTrees.MarkerDecoder
private def a : Tree := .node 0 []
private def b : Tree := .node 2 []
private def reverseBody : Tree := .node 4 [parameter 1, parameter 0]
private def fixed (i : Nat) : Option Tree := if i = 1 then some reverseBody else none
private def arg : Outer := .call 0 []
private def raw : Outer := .call 1 [(0,arg),(1,.term 0 [])]
private def frozen : Outer := .term 2 [.term 0 [],arg]
private def live (x : Tree) (i : Nat) : Option Tree := if i = 0 then some x else fixed i

example : freezeOuter fixed raw = some frozen := by native_decide
example : evalDetached (live a) frozen = some (.node 4 [a,a]) := by native_decide
example : evalDetached (live b) frozen = some (.node 4 [a,b]) := by native_decide
example : evalDetached (live b) frozen = some (.node 4 [a,b]) := by
  apply frozen_same_on_all_successes fixed raw frozen (by decide) (live b)
  · intro i t ht
    by_cases hi : i = 0
    · subst i
      simp [fixed] at ht
    · simpa [live,hi] using ht
  · decide
example : (sourceInfo frozen).calls = [(0,0)] := by native_decide
example : freezeOuter fixed (.call 1 [(0,arg)]) = none := by native_decide
example : instantiate (composeFill (fun _ => some b) (fun _ => some (parameter 1)))
    (parameter 0) = some b := by native_decide
