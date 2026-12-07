import P11.SortedMarkerFactors

open P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def ranks : Nat → Option Nat
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | _ => none

-- Operand index 1 is encountered first. Its parameter exits are also
-- encountered in order 1,0, rather than the profile's order 0,1.
private def t : Template :=
  .call 1 (.term 2 [.slot 1 (.param 1),.slot 0 (.call 0 (.slot 0 (.param 0)))])

private theorem hv : valid ranks [1,2] 2 t = true := by decide

example : (operands t).map Operand.index = [1,0] := by decide
example : (operands t).map Operand.rank = [2,1] := by decide
example : (rankedOperand ranks [1,2] 2 t hv ⟨0, by decide⟩).val = parameter 0 := by decide
example : (rankedOperand ranks [1,2] 2 t hv ⟨1, by decide⟩).val =
    .node 4 [parameter 1,parameter 0] := by decide
example : evalDetached (operandEnv t) (detach t) =
    some (.node 4 [parameter 1,parameter 0]) := by decide
example : evalDetached (operandEnv t) (detach t) = some (expand t) := eval_operands hv
example : hasRank 2 (expand t) = true := result_rank hv
example : lookup [(0,1),(2,3)] Prod.fst 1 = none := by decide
