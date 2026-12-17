import P11.CFGIsolatedRepresentative

open P11.FixedTyping.Interchange.Literal
open P11.FixedTyping.BinaryCFG

namespace P11.InterchangeSmoke

private def word : Nat → List Nat
  | 0 => [1,2]
  | 1 => [3]
  | 2 => [4]
  | 3 => [5,6]
  | _ => [1,2]

-- Both cuts are genuine. Two middle codes change order.
private def first : Span word [0,1,2,3] 1 5 :=
  Span.ofStart _ _ _ (by decide) (by simp [word]) ⟨2,by decide,by decide,by decide⟩

private def second : Span word [0,2,1,3] 1 5 :=
  Span.ofStart _ _ _ (by decide) (by simp [word]) ⟨2,by decide,by decide,by decide⟩

example : first.left = some (0,1) ∧ first.right = some (3,1) := by decide
example : first.beforeWord ++ second.inside ++ first.suffix = [1,2,4,3,5,6] := by decide
example : (intervalMarks (marks word 0 [0,1,2,3]) 1 4).card = first.mid.length+1 := by decide

-- At true block boundaries no partial-block tag is present.
private def aligned : Span word [0,1,2,3] 2 4 :=
  Span.ofStart _ _ _ (by decide) (by simp [word]) ⟨2,by decide,by decide,by decide⟩

example : aligned.left = none ∧ aligned.right = none := by decide

-- Both cuts are in fixed exterior material; it is clipped and restored
-- with no tag, while the whole indexed body of the donor is installed.
private def extFirst : PaddedSpan word [9,8] [7,6] [0,1,2,3] 1 9 :=
  paddedSpan _ _ _ _ _ _ (by simp [word]) (by decide) ⟨2,by decide,by decide,by decide⟩
private def extSecond : PaddedSpan word [9,8] [7,6] [0,2,1,3] 1 9 :=
  paddedSpan _ _ _ _ _ _ (by simp [word]) (by decide) ⟨2,by decide,by decide,by decide⟩

example : extFirst.beforeWord ++ extSecond.insideWord ++ extFirst.afterWord =
    [9,8,1,2,4,3,5,6,7,6] := by decide

-- Equal literal words at distinct indices must not alias the record.
example : render word [0] = render word [4] ∧
    (boundary word [0] 1 (by decide)).split ≠ (boundary word [4] 1 (by decide)).split := by decide

end P11.InterchangeSmoke
