import P11.TreeCuts
import P11.TreeMarkers

open P11.GroundTrees

private def a : Tree := .node 0 []
private def b : Tree := .node 2 []
private def t : Tree := .node 4 [a,.node 6 [b,a]]

example : positions t = [[],[0],[1],[1,0],[1,1]] := by decide
example : atAddress t [1,2] = none := by decide
example : replaceAt t b [1,1] = some (.node 4 [a,.node 6 [b,b]]) := by decide
example : cutAll t [([0],0),([1,0],1)] =
    some (.node 4 [parameter 0,.node 6 [parameter 1,a]]) := by decide
example : (.node 4 [parameter 0,.node 6 [parameter 1,a]] : Tree) ∈ contextCover t 2 := by decide
example : (parameter 0) ∈ contextCover t 1 := by decide
example : (.node 4 [parameter 0,.node 6 [parameter 1,a]] : Tree) ∉ contextCover t 1 := by decide
example : (.node 4 [parameter 0,.node 6 [parameter 0,a]] : Tree) ∉ contextCover t 2 := by decide

example : (OneHole.splitAddress t [1,1]).map (fun (c, x) => c.plug x) = some t := by decide

open P11.GroundTrees.MarkerSearch

example : (markers [1, 0]).length = 3 := by native_decide
example : (allocations a (markers [1])).length = 2 := by native_decide
example : [(Marker.entry 0, []), (Marker.exit 0 0, [])] ∈
    allocations a (markers [1]) := by native_decide
example : [(Marker.exit 0 0, []), (Marker.entry 0, [])] ∈
    allocations a (markers [1]) := by native_decide
example : [(Marker.entry 0, [0]), (Marker.exit 0 0, [])] ∉
    allocations a (markers [1]) := by native_decide

example : hasRank 2 (.node 4 [parameter 1, parameter 0]) = true := by decide
example : hasRank 2 (.node 4 [parameter 0, parameter 0]) = false := by decide
example : hasRank 1 (.node 3 [parameter 0]) = false := by decide
example : (.node 4 [parameter 0,.node 6 [parameter 1,a]] : Tree) ∈ contextCoverOfRank t 2 2 := by decide
