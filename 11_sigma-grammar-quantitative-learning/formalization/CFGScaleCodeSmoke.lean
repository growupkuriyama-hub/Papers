import P11.InterchangeRecordCount

open P11.FixedTyping P11.FixedTyping.BinaryCFG

namespace CFGScaleCodeSmoke

example : (([3,4,8].take 3).drop 1).sum ∈ distances (prefixPositions [3,4,8] 5) :=
  interval_weight_is_distance [3,4,8] 5 1 3 (by decide) (by decide)

private def coins : List (CodePiece ℕ) := [⟨1,10,true⟩,⟨2,6,true⟩]

example : ((CodePiece.greedy coins 29).1.map CodePiece.value) = [10,10,6] := rfl
example : CodePiece.total (CodePiece.greedy coins 29).1=26 := rfl
example : (CodePiece.greedy coins 29).2=3 := rfl

private def sparse : Finset ℕ := {0,8,16}
example : 1 ∈ Grid.goodIndices 8 0 sparse 2 := Grid.mem_goodIndices.mpr ⟨by decide,by decide⟩
example : Grid.badCount 8 0 sparse 2 = 1 := by decide

private def G : BinaryCFG Unit ℕ where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : ℕ) : Parse G () := .leaf (a := a) trivial
private def fork (p q : Parse G ()) : Parse G () := .fork trivial p q
private def tree : Parse G () := .unit (Y := ()) trivial (fork (leaf 0) (fork (leaf 1) (fork (leaf 2) (leaf 3))))
private def starts : Finset ℕ := {0,1,3}

example : tree.marksIn starts 0=3 := rfl
example : ∃ (q : Parse G ()) (c : ParseContext G () ()),
    c.plug q=tree ∧ 3<3*q.marksIn starts c.prefixWord.length ∧
      3*q.marksIn starts c.prefixWord.length ≤ 6 := by
  have hM : 3<3*tree.marksIn starts 0 := by decide
  obtain ⟨X,q,c,h₁,h₂,h₃⟩ := tree.exists_balanced_context starts 0 3 (by decide) hM
  cases X
  exact ⟨q,c,h₁,by simpa using h₂,by simpa using h₃⟩

/-- A reversed inside block is inserted before the outside order. -/
example : ([2,1,0,3] : List ℕ) ∈ Interchange.blockArrangements [1,2] [0,3] := by
  exact Interchange.mem_blockArrangements (pre:=[]) (post:=[0,3])
    (mid:=[2,1]) (List.Perm.swap 1 2 []) List.Perm.rfl
example : (Interchange.blockArrangements ([1,2] : List ℕ) [0,3]).card ≤ 12 :=
  Interchange.blockArrangements_card [1,2] [0,3]

end CFGScaleCodeSmoke
