import P13.RegularTestLocalBranch

open P13.RegularTestGraph

private def edges (p : Bool) (a : Fin 3) : Bool := if a = 2 then false else p
private def candidate (r : Bool × Bool) : Bool := r == (true, false)
private def code (r : Bool × Bool) : Nat :=
  (if r.1 then 2 else 0) + (if r.2 then 1 else 0)

example : scan edges [(true, false)] [0, 1, 2] candidate code = true := by decide
example : scan edges [(true, false)] [0, 2] candidate code = false := by decide
example : scan edges [(true, false)] [0, 1, 2] (fun _ => false) code = false := by decide

#print axioms P13.RegularTestGraph.admissible_transport
#print axioms P13.RegularTestGraph.exists_branch_here
#print axioms P13.RegularTestGraph.scan_correct
