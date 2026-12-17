import P11.LocalPeriodCellInstall

open P11.FixedTyping.BinaryCFG
open P11.FixedTyping.LocalPeriod

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : Nat) : Parse g () := .leaf (a := a) trivial
private def join (p q : Parse g ()) : Parse g () := .fork trivial p q
private def cell : Parse g () := join (leaf 1) (join (leaf 2) (leaf 1))
private def whole : Parse g () := join cell cell

private def short : ShortChoice g 1 :=
  fun _ => ⟨leaf 9,Nat.le_refl 1⟩

example : vectorCells [1] [2,3] [[4],[]] [false,true]=[1,2,3,1,1,1] := by decide

example :
    ∃ mids : List (List Nat), mids.length=2 ∧
      (∀ m ∈ mids, m.length≤(2*whole.height+1)*1) ∧
      ∀ pick : ℕ → Bool, ∃ q : Parse g (), q.yield=[]++cellWords [1] [2] pick mids 0++[] :=
  replay_cell_middles short whole [] [1] [2] [] 2 (by decide)
