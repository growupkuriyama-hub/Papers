import P11.TransitionDagReduction

namespace P11.FixedTyping.LabelledGraph.DagReduction.Smoke

open Relation

private def edge (x y : Bool) : Prop := x = false ∧ y = true

private theorem grows {x y : Bool} (h : TransGen edge x y) : x.toNat < y.toNat := by
  have link : ∀ {x y}, edge x y → Bool.toNat x < Bool.toNat y := by
    rintro _ _ ⟨rfl,rfl⟩
    decide
  induction h with
  | single h => exact link h
  | tail _ h ih => exact ih.trans (link h)

private theorem acyclic (x : Bool) : ¬ TransGen edge x x := fun h => (Nat.lt_irrefl _) (grows h)

example : ∃ p, Mergeable (delta (E:=edge) false true) p ∧
    InternalBranch (pairStep (delta (E:=edge) false true)) p :=
  (reach_iff_branch false true acyclic).mp (ReflTransGen.single ⟨rfl,rfl⟩)

-- The other orientation is acyclic but has no source-to-target path.
-- In particular, the possible resets do not create false acceptance.
example : ¬ ∃ p, Mergeable (delta (E:=edge) true false) p ∧
    InternalBranch (pairStep (delta (E:=edge) true false)) p := by
  intro h
  have hh := (reach_iff_branch true false acyclic).mpr h
  have hm {x y : Bool} (h : ReflTransGen edge x y) : x.toNat ≤ y.toNat := by
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (Nat.le_of_lt (grows (TransGen.single h)))
  exact (by decide : ¬ true.toNat ≤ false.toNat) (hm hh)

example : ShortBranch (delta (E:=edge) false true) 16 :=
  (branch_iff_short _).mp
    ((reach_iff_branch false true acyclic).mp (ReflTransGen.single ⟨rfl,rfl⟩))

end P11.FixedTyping.LabelledGraph.DagReduction.Smoke
