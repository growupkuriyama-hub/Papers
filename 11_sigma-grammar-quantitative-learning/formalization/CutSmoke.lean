import P11.TreeCuts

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
