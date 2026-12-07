import P11.MarkerOverlay
import P11.MarkerBounds

open P11.GroundTrees P11.GroundTrees.MarkerDecoder P11.GroundTrees.MarkerSearch

private def ranks : Nat → Option Nat
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | _ => none

private def a : Marked := .term 0 []
private def ia : Marked := .entry 0 (.exit 0 0 a)
private def nested : Marked := .entry 0 (.term 1 [.exit 0 0 (.entry 1 (.exit 1 0 a))])

example : (decode ranks [1] 0 ia).isSome = true := by decide
example : (decode ranks [1,1] 0 nested).isSome = true := by decide
example : (decode ranks [1] 0 (.entry 0 (.exit 1 0 a))).isNone = true := by decide
example : (decode ranks [0,0] 0 (.entry 0 (.entry 1 a))).isNone = true := by decide
example : (decode ranks [0] 1 (.entry 0 (.param 0))).isNone = true := by decide
example : (decode ranks [2] 0 (.entry 0 (.term 2 [.exit 0 0 a,.exit 0 0 a]))).isNone = true := by decide
example : (decode ranks [2] 0 (.entry 0 (.term 2 [.exit 0 1 a,.exit 0 0 a]))).isSome = true := by decide
example : (decode ranks [1] 0 (.entry 0 (.exit 0 1 a))).isNone = true := by decide
example : (decode ranks [0,0] 0 (.term 2 [.entry 0 a,.entry 0 a])).isNone = true := by decide
example : (decode ranks [] 2 (.term 2 [.param 0,.param 0])).isNone = true := by decide
example : (decode ranks [] 2 (.term 2 [.param 1,.param 0])).isSome = true := by decide
example : (decode ranks [] 0 (.term 2 [a])).isNone = true := by decide
example : (decode ranks [] 0 (.term 99 [])).isNone = true := by decide

-- Coincident stem markers, including an identity operand.
example : (decodeAllocation ranks [1] 0 (.node 0 [])
    [(Marker.entry 0, []), (Marker.exit 0 0, [])]).isSome = true := by decide
example : (decodeAllocation ranks [1] 0 (.node 0 [])
    [(Marker.exit 0 0, []), (Marker.entry 0, [])]).isNone = true := by decide
example : (recoveredTemplates ranks [1] 0 (.node 0 [])).length = 1 := by native_decide
example : (recoveredTemplates ranks [2] 0 (.node 0 [])).isEmpty = true := by native_decide

-- Both x-uses are unique; the first expands across the stem while the
-- second can only begin after the matching exit at the child edge.
example : (decodeAllocation ranks [1,1] 0 (.node 2 [.node 0 []])
    [(Marker.entry 0, []), (Marker.exit 0 0, [0]),
     (Marker.entry 1, [0]), (Marker.exit 1 0, [0])]).isSome = true := by decide

example : profiles 0 1 = [[],[0]] := by decide
example : [1,0] ∈ profiles 1 2 := by decide
example : [2] ∉ profiles 1 2 := by decide
example : (recoveredAtBounds ranks 0 1 1 (.node 0 [])).length = 3 := by native_decide
