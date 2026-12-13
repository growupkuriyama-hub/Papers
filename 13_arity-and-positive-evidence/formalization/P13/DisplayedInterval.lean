import P13.ExchangeTriples

namespace P13.OneHole
open P11.FixedTyping

variable {A : Type*}

/-- An interval between two distinct displayed sites consists of a
whole sequence starting with z, followed by the final guarded z.
Its ordinary word length is no greater than the original display. -/
theorem displayed_interval {z : Word A} {gs : List (Word A)} {i j : ℕ} (hij : i<j)
    (hj : j≤gs.length) :
    ∃ x w : Word A, x=z*w ∧ displayed z ((gs.take j).drop i)=x*z ∧
      x.length≤(displayed z gs).length := by
  let chunk := (gs.take j).drop i
  have hLen : chunk.length= j-i := by
    simp [chunk,List.length_drop,List.length_take,Nat.min_eq_left hj]
  have hne : chunk≠[] := by
    intro hnil
    rw [hnil,List.length_nil] at hLen
    omega
  have hsub : chunk.Sublist gs := (List.drop_sublist _ _).trans (List.take_sublist _ _)
  let x := (chunk.map (z*·)).prod
  have hLeading : ∃ w, x=z*w := by
    cases h : chunk with
    | nil => exact (hne h).elim
    | cons g gs =>
      refine ⟨g*(gs.map (z*·)).prod,?_⟩
      simp only [x,h,List.map_cons,List.prod_cons,mul_assoc]
  have hlenProd (xs : List (Word A)) : xs.prod.length=(xs.map FreeMonoid.length).sum := by
    induction xs with
    | nil => rfl
    | cons t xs ih => simp only [List.prod_cons,FreeMonoid.length_mul,List.map_cons,List.sum_cons,ih]
  have hs := (hsub.map (z*·)).map FreeMonoid.length
  have hN := List.Sublist.sum_le_sum hs
  have hBound : x.length≤(displayed z gs).length := by
    rw [displayed,FreeMonoid.length_mul]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    rw [show x=(chunk.map (z*·)).prod from rfl,hlenProd,hlenProd]
    exact hN (fun _ _ => Nat.zero_le _)
  obtain ⟨w,hw⟩ := hLeading
  exact ⟨x,w,hw,rfl,hBound⟩

end P13.OneHole
