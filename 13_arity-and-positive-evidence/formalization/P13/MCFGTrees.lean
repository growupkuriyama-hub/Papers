import P13.MCFGAnnotation
import Mathlib.Data.Fintype.BigOperators

/-! Recursive positive MCFG parse trees and their product with an
epsilon-free finite automaton. Product acceptance is proved on the
same tree, so it does not silently change the number of nodes. -/
namespace P13.MCFG

open P11.FixedTyping

universe u v w
variable {A : Type u} {N : Type v} {Q : Type w}

structure Shape (A N : Type*) (fan : N → ℕ) (head : N) where
  rank : ℕ
  child : Fin rank → N
  template : Rule A (fan head) (fun i => fan (child i))

structure Grammar (A N : Type*) where
  fan : N → ℕ
  fan_pos : ∀ X, 0<fan X
  rules : ∀ X, Set (Shape A N fan X)

abbrev Label (G : Grammar A N) (Q : Type*) := (X : N) × (Fin (G.fan X) → Q×Q)

inductive Tree (G : Grammar A N) : N → Type (max u v)
  | node {X : N} (r : Shape A N G.fan X) (legal : r∈G.rules X)
      (children : (i : Fin r.rank) → Tree G (r.child i)) : Tree G X

namespace Tree

variable {G : Grammar A N} {X : N}

def eval : {Y : N} → Tree G Y → Tuple A (G.fan Y)
  | _, .node r _ kids => r.template.eval (fun i => (kids i).eval)

def nodes : {Y : N} → Tree G Y → ℕ
  | _, .node r _ kids => 1+(List.ofFn fun i : Fin r.rank => (kids i).nodes).sum

theorem node_weight (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) :
    TupleContext.totalLength (Tree.node r hr kids).eval =
      letters (List.ofFn r.template.body).flatten +
        (List.ofFn fun i => TupleContext.totalLength (kids i).eval).sum :=
  sum_rule_weight r.template fun i => (kids i).eval

def annotated (edge : Q → A → Q → Prop) :
    {Y : N} → Tree G Y → (Fin (G.fan Y) → Q×Q) → Prop
  | _, .node r _ kids, outer =>
    ∃ jump : Var (fun i => G.fan (r.child i)) → Q × Q,
      (∀ j, LocalRun edge jump (outer j).1 (r.template.body j) (outer j).2) ∧
      ∀ i, (kids i).annotated edge (fun j => jump ⟨i,j⟩)

theorem annotated_iff_runs (edge : Q → A → Q → Prop) (tree : Tree G X)
    (outer : Fin (G.fan X) → Q×Q) :
    tree.annotated edge outer ↔
      ∀ j, Path edge (outer j).1 (tree.eval j).val.toList (outer j).2 := by
  induction tree with
  | node r hr kids ih =>
    constructor
    · rintro ⟨jump,hRows,hChildren⟩
      apply (r.template.annotation_iff edge (fun i => (kids i).eval) outer).mpr
      refine ⟨jump,hRows,?_⟩
      rintro ⟨i,j⟩
      exact (ih i (fun j => jump ⟨i,j⟩)).mp (hChildren i) j
    · intro h
      obtain ⟨jump,hRows,hChildren⟩ :=
        (r.template.annotation_iff edge (fun i => (kids i).eval) outer).mp h
      refine ⟨jump,hRows,fun i => ?_⟩
      exact (ih i (fun j => jump ⟨i,j⟩)).mpr (fun j => hChildren ⟨i,j⟩)

end Tree

theorem annotation_card [Fintype N] [Fintype Q] (G : Grammar A N) (f : ℕ)
    (hf : ∀ X, G.fan X≤f) :
    Fintype.card (Label G Q) ≤ Fintype.card N * (Fintype.card Q)^(2*f) := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : N, (Fintype.card Q)^(2*f) := by
      apply Finset.sum_le_sum
      intro X _
      simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,←pow_two,←pow_mul]
      by_cases hQ : Fintype.card Q=0
      · have hp := G.fan_pos X
        simp only [hQ,zero_pow (by omega : 2*G.fan X≠0),Nat.zero_le]
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hQ) (by have := hf X; omega)
    _ = _ := by simp [Nat.mul_comm]

end P13.MCFG
