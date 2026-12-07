import P11.SourceCompiler
import P11.SourceNormalization

open P11.GroundTrees P11.GroundTrees.MarkerDecoder

private def ranks : Nat → Option Nat
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | _ => none

private def swapped : Tree := .node 4 [parameter 1,parameter 0]
private def env (i : Nat) : Option Tree := if i = 0 then some swapped else none
private def src : Outer := .call 0 [(0,.param 0),(1,.param 1)]
private def target : Template :=
  .call 0 (.term 2 [.slot 1 (.param 1),.slot 0 (.param 0)])

private theorem ready : SourceReady ranks env src := by
  refine ⟨by decide, ⟨True.intro, True.intro, True.intro⟩, swapped, by decide, by decide, ?_⟩
  simp [swapped,alphabetTree,alphabetForest,ranks,parameter]

example : (inlineOuter env src).isSome = true := by decide
example : evalDetached env src = some swapped := by decide
example : (inlineOuter env (.call 1 [])).isNone = true := by decide
example : (inlineOuter env (.call 0 [(0,.param 0)])).isNone = true := by decide
example : (readBody [] (.node 3 [.node 0 []])).isNone = true := by decide
example : (readBody [] (.node 0 [])).isSome = true := by decide

example : ∃ t, inlineOuter env src = some t ∧ evalDetached env src = some (expand t) ∧
    t ∈ recoveredTemplates ranks [2] 2 (expand t) :=
  compile_source ranks env [2] 2 src ready (by decide) (by decide)

example : inlineOuter env src = some target := by rfl

-- Detachment exposes the reorder; a literal comparison must not be
-- mistaken for equality of valid keyed applications.
example : decide (detach target = src) = false := by decide

private def nestedEnv (i : Nat) : Option Tree :=
  if i = 0 then some (parameter 0) else if i = 1 then some (.node 0 []) else none

example : (inlineOuter nestedEnv (.call 0 [(0,.call 1 [])])).isSome = true := by decide
example : evalDetached nestedEnv (.call 0 [(0,.call 1 [])]) = some (.node 0 []) := by decide

example : normalOuter (detach target) = normalOuter src :=
  inline_normal ranks env src target ready rfl

example : decide (normalOuter (.term 2 [.param 0,.param 1]) =
    normalOuter (.term 2 [.param 1,.param 0])) = false := by decide

example : decide (normalOuter (.call 0 [(0,.param 0),(1,.param 1)]) =
    normalOuter (.call 0 [(1,.param 0),(0,.param 1)])) = false := by decide
