import P13.MoveSearch
import P13.BoundedShape

/-! Combine executable internal cut selection with the arbitrary-offset scan.
The reduction driver and metered runtime are separate milestones. -/
namespace P13.Search

open P11.FixedTyping

variable {A S : Type*} [Fintype A] [LinearOrder A] [Semigroup S]
  [Fintype S] [DecidableEq S]

def selectedMove (s : PosWord A →ₙ* S) (x : Word A) : Option (Word A) :=
  firstMove (blockLength A S) (selectCut s) x.toList

theorem chosen_agrees (s : PosWord A →ₙ* S) {D : LoopCut A}
    (hD : D ∈ chosen (blockLength A S) (selectCut s)) : D.Agrees s :=
  (selectCut_sound s hD.1).2.2

theorem selectedMove_sound (s : PosWord A →ₙ* S) {x y : Word A}
    (h : selectedMove s x = some y) :
    Decreasing (chosen (blockLength A S) (selectCut s)) x y := by
  simpa only [FreeMonoid.ofList_toList] using
    firstMove_sound (blockLength A S) (selectCut s) h

private theorem none_shape_of_cover (c : ℕ) (hC : 0 < c)
    (choose : List A → Option (LoopCut A))
    (htotal : ∀ b : Fin c → A, ∃ D, choose (List.ofFn b) = some D)
    (hspelling : ∀ b : Fin c → A, ∀ D, choose (List.ofFn b) = some D →
      fullBlock b = D.z 1)
    (x : Word A) (h : firstMove c choose x.toList = none) :
    BoundedShape c (9*Fintype.card A^c+1) x := by
  let cut (b : Fin c → A) := Classical.choose (htotal b)
  have hSelect (b : Fin c → A) : choose (List.ofFn b) = some (cut b) :=
    Classical.choose_spec (htotal b)
  have hZ (b : Fin c → A) : fullBlock b = (cut b).z 1 :=
    hspelling b (cut b) (hSelect b)
  have hCut (b : Fin c → A) : cut b ∈ chosen c choose := by
    refine ⟨?_,?_⟩
    · rw [← hZ b]
      exact hSelect b
    · rw [← hZ b]
      exact List.length_ofFn
  exact irreducible_bounded_shape c hC cut _ hCut hZ x
    ((firstMove_none_iff c choose x).mp h)

theorem selectedMove_none_shape (s : PosWord A →ₙ* S) {x : Word A}
    (h : selectedMove s x = none) :
    BoundedShape (blockLength A S) (9*Fintype.card A^(blockLength A S)+1) x := by
  apply none_shape_of_cover (blockLength A S) (by unfold blockLength; omega) (selectCut s)
  · intro b
    exact selectCut_exists s (List.ofFn b) (by simp only [List.length_ofFn]; exact Nat.le_refl _)
  · intro b D hD
    exact (selectCut_sound s hD).2.1.symm
  · exact h

end P13.Search
