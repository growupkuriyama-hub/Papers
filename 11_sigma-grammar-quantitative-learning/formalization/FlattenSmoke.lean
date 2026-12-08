import P11.FlattenLinear

open P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def a : Tree := .node 0 []
private def b : Tree := .node 2 []
private def wrap (x : Tree) : Tree := .node 4 [x,a]
private def raw : Outer := .call 0 []
private def wrapRaw : Outer := .term 2 [raw,.term 0 []]
private def inlineOne (child : Outer) := inlineSymbolic (fun j => if j = 0 then some child else none) wrapRaw
private def twice : Option Outer := (inlineOne (identitySource 0)).bind inlineOne
private def env (t : Tree) (i : Nat) := if i = 0 then some t else none

example : twice = some (.term 2 [.term 2 [raw,.term 0 []],.term 0 []]) := by native_decide
example : twice.bind (evalDetached (env a)) = some (wrap (wrap a)) := by native_decide
example : twice.bind (evalDetached (env b)) = some (wrap (wrap b)) := by native_decide
example : twice.bind (fun o => some (sourceInfo o).calls) = some [(0,0)] := by native_decide
example : substOuter (fun _ => none) (.param 0) = none := by decide
