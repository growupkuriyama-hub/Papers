import P13.RegularTestScanWork

open P13.RegularTestGraph

private def edges (x : Bool) (i : Fin 3) := if i = 2 then false else x
private def ids (r : Bool × Bool) := (if r.1 then 2 else 0) + (if r.2 then 1 else 0)
private def mark (r : Bool × Bool) := r == (true, false)

-- Skip one unmarked pair; take one successful branch without reading the tail.
example : scanWork edges [0, 1, 2] mark ids
    [(false, true), (true, false), (false, false)] = (true, 28) := by decide
-- With a single returning letter, scan the remaining unmarked pairs.
example : scanWork edges [0, 2] mark ids
    [(false, true), (true, false), (false, false)] = (false, 26) := by decide

#print axioms P13.RegularTestGraph.countLabels_exact
#print axioms P13.RegularTestGraph.scanWork_exact
#print axioms P13.RegularTestGraph.scanWork_bound
