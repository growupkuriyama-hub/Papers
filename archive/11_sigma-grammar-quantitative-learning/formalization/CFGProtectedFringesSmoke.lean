import P11.CFGProtectedFringes
import P11.LocalPeriodBalancedExchange

open P11.FixedTyping.BinaryCFG

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def leaf (a : Nat) : Parse g () := .leaf (a := a) trivial
private def ctx : ParseContext g () () := .left trivial .hole (leaf 2)
private def before : Parse g () := ctx.plug (leaf 1)
private def one : Mark g before := Mark.locate (leaf 1) (leaf 9) ctx

example :
    ∃ (x : Located g) (m : Mark g before), m.locations 0=[x] ∧
      x.1=1 ∧ x.width=1 ∧ x.2.word true=x.2.word false :=
  Mark.exists_unchanged_leaf before 1 (by decide)

example :
    ∃ (m : Mark g before) (extra : List (Located g)),
      extra.map Prod.fst=[1] ∧
      (∀ z ∈ extra, z.width=1 ∧ z.2.word true=z.2.word false) ∧
      ∀ z, z∈m.locations 0 ↔ z∈one.locations 0 ∨ z∈extra := by
  apply Mark.protect_positions one [1] (by simp)
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    decide
  · intro i hi x hx
    obtain rfl := List.mem_singleton.mp hi
    simp only [one,Mark.locate_exact,List.mem_singleton] at hx
    subst x
    exact Or.inl (by decide)
