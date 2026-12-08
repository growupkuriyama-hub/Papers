import P11.TreeChart
import Mathlib.Data.Finset.Card

namespace P11.GroundTrees
namespace RankZeroDAG

/- Rank-zero syntax: a reference inserts an entire ground tree. -/
mutual
  inductive Template where
    | ref (i : Nat)
    | node (label : Nat) (children : Templates)
  inductive Templates where
    | nil
    | cons (head : Template) (tail : Templates)
end

mutual
  def Template.eval (env : Nat → Tree) : Template → Tree
    | .ref i => env i
    | .node f ts => .node f (ts.eval env)
  def Templates.eval (env : Nat → Tree) : Templates → List Tree
    | .nil => []
    | .cons t ts => t.eval env :: ts.eval env
end

mutual
  def Template.cost : Template → Nat
    | .ref _ => 0
    | .node _ ts => ts.cost + 1
  def Templates.cost : Templates → Nat
    | .nil => 0
    | .cons t ts => t.cost + ts.cost
end

/- Keep the roots of newly built subtrees; do not traverse references. -/
mutual
  def Template.fresh (env : Nat → Tree) : Template → List Tree
    | .ref _ => []
    | .node f ts => .node f (ts.eval env) :: ts.fresh env
  def Templates.fresh (env : Nat → Tree) : Templates → List Tree
    | .nil => []
    | .cons t ts => t.fresh env ++ ts.fresh env
end

mutual
  theorem Template.fresh_length (env : Nat → Tree) : ∀ t : Template,
      (t.fresh env).length = t.cost
    | .ref _ => rfl
    | .node _ ts => by simp [Template.fresh, Template.cost, ts.fresh_length env]
  theorem Templates.fresh_length (env : Nat → Tree) : ∀ ts : Templates,
      (ts.fresh env).length = ts.cost
    | .nil => rfl
    | .cons t ts => by
        simp [Templates.fresh, Templates.cost, t.fresh_length env, ts.fresh_length env]
end

mutual
  def Template.refs : Template → List Nat
    | .ref i => [i]
    | .node _ ts => ts.refs
  def Templates.refs : Templates → List Nat
    | .nil => []
    | .cons t ts => t.refs ++ ts.refs
end

mutual
  theorem Template.subtree_source (env : Nat → Tree) (u : Tree) : ∀ t : Template,
      Subtree u (t.eval env) → u ∈ t.fresh env ∨ ∃ i ∈ t.refs, Subtree u (env i)
    | .ref i, h => Or.inr ⟨i, by simp [Template.refs], h⟩
    | .node f ts, h => by
        change Subtree u (.node f (ts.eval env)) at h
        rw [Template.fresh, List.mem_cons]
        cases h with
        | refl => exact Or.inl (Or.inl rfl)
        | descend hm hs =>
            rcases ts.subtree_source env u hm hs with hh | hh
            · exact Or.inl (Or.inr hh)
            · simpa [Template.refs] using Or.inr hh
  theorem Templates.subtree_source (env : Nat → Tree) (u : Tree) : ∀ (ts : Templates)
      {v}, v ∈ ts.eval env → Subtree u v →
      u ∈ ts.fresh env ∨ ∃ i ∈ ts.refs, Subtree u (env i)
    | .nil, _, hm, _ => by simp [Templates.eval] at hm
    | .cons t ts, _, hm, hs => by
        rw [Templates.eval, List.mem_cons] at hm
        rw [Templates.fresh, List.mem_append]
        simp only [Templates.refs]
        rcases hm with rfl | hm
        · rcases t.subtree_source env u hs with h | h
          · exact Or.inl (Or.inl h)
          · obtain ⟨i, hi, hu⟩ := h
            exact Or.inr ⟨i, List.mem_append_left _ hi, hu⟩
        · rcases ts.subtree_source env u hm hs with h | h
          · exact Or.inl (Or.inr h)
          · obtain ⟨i, hi, hu⟩ := h
            exact Or.inr ⟨i, List.mem_append_right _ hi, hu⟩
end

/-- Number of reachable nodes in the minimal ordinary subtree DAG. -/
def dagSize (t : Tree) : Nat := (subtrees t).toFinset.card

/-- Each terminal occurrence contributes at most one new DAG node. -/
theorem dagSize_step (t : Template) (env : Nat → Tree) (pool : Finset Tree)
    (hpool : ∀ i ∈ t.refs, ∀ u, Subtree u (env i) → u ∈ pool) :
    dagSize (t.eval env) ≤ pool.card + t.cost := by
  calc
    dagSize (t.eval env) ≤ (pool ∪ (t.fresh env).toFinset).card := by
      apply Finset.card_le_card
      intro u hu
      rw [List.mem_toFinset, mem_subtrees] at hu
      rcases t.subtree_source env u hu with h | ⟨i, hi, h⟩
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
      · exact Finset.mem_union_left _ (hpool i hi u h)
    _ ≤ pool.card + (t.fresh env).toFinset.card := Finset.card_union_le _ _
    _ ≤ pool.card + t.cost := by
      rw [← t.fresh_length env]
      exact Nat.add_le_add_left (List.toFinset_card_le _) _

/-- A program can reference any previously built value, but never a future
one. Count terminal occurrences with multiplicity, not distinct symbols. -/
inductive Program (C : Nat) : List Tree → List Tree → Nat → Nat → Prop
  | nil (acc : List Tree) : Program C acc acc 0 0
  | step {acc out : List Tree} {l c : Nat}
      (t : Template) (env : Nat → Tree)
      (ready : ∀ i ∈ t.refs, env i ∈ acc)
      (bounded : t.cost ≤ C)
      (tail : Program C (t.eval env :: acc) out l c) :
      Program C acc out (l + 1) (t.cost + c)

def inventory (acc : List Tree) : Finset Tree :=
  (acc.flatMap subtrees).toFinset

theorem mem_inventory {u : Tree} {acc : List Tree} :
    u ∈ inventory acc ↔ ∃ v ∈ acc, Subtree u v := by
  simp only [inventory, List.mem_toFinset, List.mem_flatMap, mem_subtrees]

theorem Program.inventory_bound {acc out : List Tree} {C l c : Nat}
    (p : Program C acc out l c) :
    (inventory out).card ≤ (inventory acc).card + c := by
  induction p with
  | nil => simp
  | @step acc out l c t env ready bounded tail ih =>
      have incl : inventory (t.eval env :: acc) ⊆
          inventory acc ∪ (t.fresh env).toFinset := by
        intro u hu
        obtain ⟨v, hv, huv⟩ := mem_inventory.mp hu
        rw [List.mem_cons] at hv
        rcases hv with rfl | hv
        · rcases t.subtree_source env u huv with hf | ⟨i, hi, hs⟩
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hf)
          · exact Finset.mem_union_left _ (mem_inventory.mpr ⟨_, ready i hi, hs⟩)
        · exact Finset.mem_union_left _ (mem_inventory.mpr ⟨_, hv, huv⟩)
      have added : (inventory (t.eval env :: acc)).card ≤
          (inventory acc).card + t.cost :=
        (Finset.card_le_card incl).trans <| (Finset.card_union_le _ _).trans <|
          Nat.add_le_add_left ((List.toFinset_card_le _).trans_eq (t.fresh_length env))
            _
      exact ih.trans (by omega)

theorem dagSize_le_inventory {v : Tree} {acc : List Tree} (hv : v ∈ acc) :
    dagSize v ≤ (inventory acc).card := by
  apply Finset.card_le_card
  intro u hu
  exact mem_inventory.mpr ⟨v, hv, mem_subtrees.mp (List.mem_toFinset.mp hu)⟩

theorem Program.cost_bound {acc out : List Tree} {C l c : Nat}
    (p : Program C acc out l c) : c ≤ C * l := by
  induction p with
  | nil => simp
  | step _ _ _ bounded _ ih =>
      rw [Nat.mul_succ]
      omega

/-- The quantitative counting part of Prop. 6.2. The program construction
from a typed grammar and the characteristic-sample bridge are separate. -/
theorem observation_bound {out : List Tree} {t : Tree} {n C l c : Nat}
    (p : Program C [] out l c) (ht : t ∈ out) (hl : l ≤ 2*n) :
    dagSize t ≤ 2*C*n := by
  have hi := p.inventory_bound
  have hc := p.cost_bound.trans (Nat.mul_le_mul_left C hl)
  simp [inventory] at hi
  exact (dagSize_le_inventory ht).trans (hi.trans (by
    simpa [Nat.mul_assoc, Nat.mul_left_comm] using hc))

end RankZeroDAG
end P11.GroundTrees
