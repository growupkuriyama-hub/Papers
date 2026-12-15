import P13.RegularTestPipeline

open P13.RegularTestGraph P11.GraphDFS
open P11.FixedTyping.LabelledGraph (pairRoots reverseRows)

private def d (p : Bool) (a : Fin 3) := if a = 2 then false else p
private def ids (p : Bool) : Nat := if p then 1 else 0
private def R := pairRoots [false, true]
private def L : List (Fin 3) := [0,1,2]

-- Reset from (true,false) is retained in the reverse diagonal row.
example : (true,false) ∈ reverseRows (filteredEntries d R L ids) (false,false) := by decide
-- By contrast the other orientation would leave the second component.
example : (false,true) ∉ reverseRows (filteredEntries d R L ids) (false,false) := by decide

#print axioms P13.RegularTestGraph.labelled_components
#print axioms P13.RegularTestGraph.filteredRows_arc
#print axioms P13.RegularTestGraph.regular_test_pipeline
#print axioms P13.RegularTestGraph.regular_test_quadratic
#print axioms P13.RegularTestGraph.regular_test_fibre_quadratic
