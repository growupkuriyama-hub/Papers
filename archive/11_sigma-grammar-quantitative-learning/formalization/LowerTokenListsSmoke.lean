import P11.LowerLogicalExchange

open P11.FixedTyping.LowerSourceParser P11.FixedTyping.LowerTokenLists

private def w : List Letter := [.leaf,.full,.reduced]
example : tokens 48 39 w 39 49 = [.leaf,.full] := by decide
example : tokens 48 39 w 40 47 = [] := by decide
example : tokens 48 39 w 40 48 = [.full] := by decide
example : tokens 48 39 w 87 48 = [.full] := by decide
example : tokens 48 39 w 87 49 = [.full,.reduced] := by decide
example : tokens 48 39 w 0 39 ++ tokens 48 39 w 39 49 ++ tokens 48 39 w 88 56 = w :=
  partition_tokens (by decide) (by decide)
