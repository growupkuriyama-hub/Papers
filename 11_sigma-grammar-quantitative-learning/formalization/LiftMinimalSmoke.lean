import P11.CanonicalTreeEval

open P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def ranks (f : Nat) : Option Nat :=
  if f < 2 then some 0 else if f = 2 then some 2 else none
private local instance (t : Tree) : Decidable (alphabetTree ranks t) := alphabetDecision ranks t
private def a : LegalValue ranks 0 := ⟨⟨.node 0 [],by decide⟩,by decide⟩
private def b : LegalValue ranks 0 := ⟨⟨.node 2 [],by decide⟩,by decide⟩
private def lr : LegalValue ranks 2 := ⟨⟨.node 4 [parameter 0,parameter 1],by decide⟩,by decide⟩
private def rl : LegalValue ranks 2 := ⟨⟨.node 4 [parameter 1,parameter 0],by decide⟩,by decide⟩
private def fillings (j : Fin 2) := if j.val = 0 then a else b
private def alg (f : Nat) (xs : List Bool) : Bool :=
  if f = 0 then false else if f = 1 then true else xs.headD false
private def E := canonicalTreeFunctions (ranks := ranks) alg false

example : (groundFill lr fillings).val.val = .node 4 [a.val.val,b.val.val] := by native_decide
example : (groundFill rl fillings).val.val = .node 4 [b.val.val,a.val.val] := by native_decide
example : E.eval 2 lr (fun j => groundObserver alg false (fillings j)) = false := by native_decide
example : E.eval 2 rl (fun j => groundObserver alg false (fillings j)) = true := by native_decide
example : E.eval 2 lr (fun j => groundObserver alg false (fillings j)) =
    groundObserver alg false (groundFill lr fillings) :=
  E.ground 2 lr fillings
example : E.eval 2 lr ≠ E.eval 2 rl := by
  intro h
  have e := congrFun h (fun j => groundObserver alg false (fillings j))
  exact (show false ≠ true by decide) e
