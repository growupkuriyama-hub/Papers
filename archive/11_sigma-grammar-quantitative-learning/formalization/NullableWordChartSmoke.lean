import P11.NullableWordChart

namespace P11.FixedTyping.NullableWordChartSmoke

open NullableBinaryCFG

private def R : RuleTable (Fin 3) Bool where
  initial := {0}
  empty := {1}
  letter := {(2,true)}
  unit := {(0,1),(1,0)}
  pair := {(0,1,2),(0,2,1)}

-- Nullable left and right splits, and a unit cycle.
example : R.acceptsWord [] = true := by decide
example : R.acceptsWord [true] = true := by decide
example : R.acceptsWord [true,true] = true := by decide
example : R.acceptsWord [false] = false := by decide

-- Negative control: a cycle alone must not establish nullability.
private def ungrounded : RuleTable (Fin 3) Bool := {R with empty := ∅, letter := ∅}
example : ungrounded.acceptsWord [] = false := by decide

private def repeatedPremise : RuleTable (Fin 2) Bool where
  initial := {0}
  empty := {1}
  letter := ∅
  unit := ∅
  pair := {(0,1,1)}

-- Both premises coincide on the empty span: its one derivation can
-- supply two uses of the same empty subtree.
example : repeatedPremise.acceptsWord [] = true := by decide

end P11.FixedTyping.NullableWordChartSmoke
