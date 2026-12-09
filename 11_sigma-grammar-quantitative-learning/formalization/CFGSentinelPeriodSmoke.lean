import P11.CFGGridSelection
import P11.SentinelCodeProduct
import P11.SentinelCodeWeights

open P11.FixedTyping P11.FixedTyping.BinaryCFG

namespace CFGSentinelPeriodSmoke

private def G : BinaryCFG Unit ℕ where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : ℕ) : Parse G () := .leaf (a := a) trivial
private def fork (p q : Parse G ()) : Parse G () := .fork trivial p q
private def aa : Parse G () := fork (leaf 0) (leaf 0)
private def p : Parse G () := fork (fork aa (leaf 0)) (fork aa (fork (leaf 0) aa))
private def marked : Mark G p :=
  .both (.left (.atRoot aa (leaf 1)))
    (.both (.atRoot aa (leaf 2)) (.right (.atRoot aa (leaf 3))))

private def short : ShortChoice G 1 := fun {X} _ =>
  match X with | () => ⟨leaf 0,by decide⟩

example : (marked.locations 0).map Prod.fst = [0,3,6] := rfl
example : ((marked.keepPositions (fun n => n != 3) 0).map fun m =>
    (m.locations 0).map Prod.fst).getD [] = [0,6] := rfl
example : ((marked.keepPositions (fun n => n != 3) 0).map fun m =>
    ((m.compile short).layout.middle.map fun x => (Layout.oldGap x.1).length)).getD []
    = [4] := rfl
example : distances ((marked.locations 0).map Prod.fst) = [3,6,3] := rfl
example : distanceGcd (distances ((marked.locations 0).map Prod.fst)) = 3 := by decide

private def starts : Finset ℕ := {0,2,4}
example : Grid.Good 8 0 starts 0 := by decide
example : ¬ Grid.Good 8 1 starts 0 := by decide
example : Grid.badCount 8 0 starts 1 = 0 := by decide
example : Grid.badCount 8 1 starts 1 = 1 := by decide
example : ∃ t ⊆ starts, t.card=2 ∧ ∀ x ∈ t, ∀ y ∈ t, x<y → 1≤y-x ∧ y-x<8 := by
  exact Grid.good_separated_starts (B:=8) (h:=0) (i:=0) (s:=starts) (by decide) (by decide)

example : CodeWeights.Superincreasing [16,4,1] := by
  apply CodeWeights.superincreasing_of_ratio
  · intro x hx
    simp at hx
    omega
  · exact ⟨by decide,by decide,trivial⟩

example : CodeWeights.selectedSum [16,4,1] [true,false,true] = 17 := rfl
example : CodeWeights.selectedSum [16,4,1] [true,true,false] = 20 := rfl

end CFGSentinelPeriodSmoke
