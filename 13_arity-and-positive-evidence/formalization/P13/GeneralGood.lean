import P13.GeneralWitness
import P13.GeneralSurround

/-! The last claim of Lemma 2.4(a): if all rules used in a sentence tree are good, then
the words around a node form a context. -/
namespace P13.General

open Finset

variable {A N : Type*}

/-- Good templates: no output component is empty, and no two variables of one child are
adjacent. Linearity and order are part of the definition of a grammar. -/
def GoodRule (r : Rule A N) : Prop := ∀ row ∈ r.body, row ≠ [] ∧ Sep row

/-- The good rules of a grammar. Its trees are the trees that use only good rules. -/
def goodPart (G : Grammar A N) : Grammar A N where
  fan := G.fan
  fan_pos := G.fan_pos
  start := G.start
  start_fan := G.start_fan
  rules := {x | x ∈ G.rules ∧ GoodRule x.2}
  rows := fun X r h => G.rows X r h.1
  bound := fun X r h => G.bound X r h.1
  ordered := fun X r h => G.ordered X r h.1

variable {G : Grammar A N}

theorem good_pos {X : N} {y : Tup A} (h : Der (goodPart G) X y) : Pos y := by
  induction h with
  | @node X r hr ys kids ih =>
    intro u hu
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hu
    refine spell_ne (hr.2 row hrow).1 fun p hp => ?_
    obtain ⟨h1, h2⟩ := child_index hr (mem_vars_flatten hrow hp)
    exact comp_ne (ih _ h1) (by rw [(kids _ h1).length]; exact h2)

theorem good_context {X : N} {vs : Tup A} (h : Ctx (goodPart G) X vs) :
    Inner vs ∧ vs.length = G.fan X + 1 := by
  refine ⟨?_, h.length⟩
  induction h with
  | root => intro u hu; simp at hu
  | @step X vs hX r hr i hi ys kids ih =>
    refine cut_inner _ _ _ (adj_join (by omega) r.body 0 ?_ ?_ (fun row hrow => (hr.2 row hrow).2) ?_)
    · rw [Function.update_self, hX.length, (goodPart G).rows _ _ hr]; omega
    · intro j h1 h2
      rw [Function.update_self] at h2 ⊢
      exact inner_comp ih h1 h2
    · intro p hp hpi
      obtain ⟨h1, h2⟩ := child_index hr hp
      rw [Function.update_of_ne (by omega)]
      exact comp_ne (good_pos (kids _ h1 hpi)) (by rw [(kids _ h1 hpi).length]; exact h2)

end P13.General
