import P11.LocalPeriodCutTags

open P11.FixedTyping.Interchange.Literal

private def word : Nat → List Nat
  | 0 => [1,2]
  | 1 => [3]
  | 2 => [4]
  | 3 => [5,6]
  | _ => [1,2]

private def a : PaddedSpan word [] [] [0,1,2,3] 1 5 :=
  paddedSpan _ _ _ _ _ _ (by simp [word]) (by decide) ⟨2,by decide,by decide,by decide⟩

-- The same partial codes are cut at different absolute positions.
private def b : PaddedSpan word [] [] [1,0,3,2] 2 4 :=
  paddedSpan _ _ _ _ _ _ (by simp [word]) (by decide) ⟨3,by decide,by decide,by decide⟩

example : a.leftTag = b.leftTag ∧ a.rightTag = b.rightTag := by decide
example : a.beforeWord ++ b.insideWord ++ a.afterWord = [1,2,5,6] := by decide

example : a.beforeWord ++ b.insideWord ++ a.afterWord =
    [] ++ render word (a.body.pre ++ piece a.body.left ++ b.body.mid ++
      piece a.body.right ++ a.body.post) ++ [] :=
  a.splice_of_tags b (by decide) (by decide)

-- A boundary is a different tag from either type of clipping.
private def c : PaddedSpan word [] [] [0,1,2,3] 2 4 :=
  paddedSpan _ _ _ _ _ _ (by simp [word]) (by decide) ⟨2,by decide,by decide,by decide⟩

example : c.leftTag ≠ a.leftTag ∧ c.rightTag ≠ a.rightTag := by decide
