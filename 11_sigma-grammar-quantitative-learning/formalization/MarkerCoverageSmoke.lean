import P11.MarkerCoverage
import P11.MarkerSearchBound

open P11.GroundTrees P11.GroundTrees.MarkerDecoder P11.GroundTrees.MarkerSearch

private def ranks : Nat → Option Nat
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | _ => none

private def leaf : Template := .term 0 []
private def identity : Template := .call 0 (.slot 0 leaf)
private def nested : Template :=
  .call 1 (.term 1 [.slot 0 (.call 0 (.slot 0 leaf))])
private def reversedExits : Template :=
  .call 0 (.term 2 [.slot 1 (.param 1), .slot 0 (.param 0)])
private def twins : Template := .term 2 [identity,.call 1 (.slot 0 leaf)]

-- Complete coverage of an identity, reordered operands, reordered
-- parameter exits, and structurally identical sibling values.
example : identity ∈ recoveredTemplates ranks [1] 0 (expand identity) :=
  recoveredTemplates_complete (by decide)
example : nested ∈ recoveredTemplates ranks [1,1] 0 (expand nested) :=
  recoveredTemplates_complete (by decide)
example : reversedExits ∈ recoveredTemplates ranks [2] 2 (expand reversedExits) :=
  recoveredTemplates_complete (by decide)
example : twins ∈ recoveredTemplates ranks [1,1] 0 (expand twins) :=
  recoveredTemplates_complete (by decide)
example : ([2],reversedExits) ∈ recoveredAtBounds ranks 2 2 1 (expand reversedExits) :=
  (recoveredAtBounds_exact _ _ _ _ _ _ _).mpr ⟨by decide,rfl,by decide⟩

-- An explicit record distinguishes both equal sibling subtrees.
example : record [] (encode twins) =
    [(Marker.entry 0,[0]),(Marker.exit 0 0,[0]),
     (Marker.entry 1,[1]),(Marker.exit 1 0,[1])] := by decide
example : record [] (encode nested) =
    [(Marker.entry 1,[]),(Marker.exit 1 0,[0]),
     (Marker.entry 0,[0]),(Marker.exit 0 0,[0])] := by decide
example : (overlay (record [] (encode reversedExits)) [] (expand reversedExits)).isSome = true :=
  by decide

example : (searchCuts ranks 0 1 1 (.node 0 [])).length = 3 := by native_decide
example : (searchCuts ranks 1 1 1 (.node 0 [])).length = 2 := by native_decide
example : (searchCuts ranks 2 1 1 (.node 0 [])).isEmpty = true := by native_decide
