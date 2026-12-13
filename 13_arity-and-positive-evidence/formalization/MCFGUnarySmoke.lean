import P13.MCFGContractionWeight

open P13 P13.MCFG P11.FixedTyping

private abbrev counts (_ : Fin 1) : ℕ := 2
private def pos (a : Char) : PosWord Char :=
  ⟨FreeMonoid.ofList [a],by intro h; exact List.cons_ne_nil a [] (FreeMonoid.ofList.injective h)⟩

private def straight : Rule Char 2 counts where
  body i := [.inr ⟨0,i⟩]
  positive _ := by simp
  linear := .refl _

private def backwards : Rule Char 2 counts where
  body i := [.inr ⟨0,if i=0 then 1 else 0⟩]
  positive _ := by simp
  linear := .swap _ _ _

private theorem straightNonAdjacent : straight.NonAdjacent := by
  intro i p q v w h
  have hl := congrArg List.length h
  simp only [straight,List.length_singleton,List.length_append,List.length_cons,List.length_nil] at hl
  omega

private theorem straightOrdered : straight.Ordered := by
  intro i
  rw [Subsingleton.elim i 0]
  rfl

example (x : Fin 1 → Tuple Char 2) : straight.eval x=x 0 :=
  pure_unary_identity straight straightOrdered straightNonAdjacent rfl x

private def tuple (_ : Fin 1) (i : Fin 2) : PosWord Char :=
  if i=0 then pos 'a' else pos 'b'

-- Linearity and equal weight alone are not enough for the ordered identity.
example : (backwards.eval tuple 0).val.toList=['b'] := by decide
example : ¬ backwards.Ordered := by
  intro h
  have h' := congrArg (List.map fun (v : Var counts) => v.2.val) (h 0)
  change [1,0]=[0,1] at h'
  cases h'
