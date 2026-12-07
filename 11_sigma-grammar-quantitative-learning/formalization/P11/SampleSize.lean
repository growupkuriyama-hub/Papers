import P11.Characteristic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace P11
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)} {N : S → Type n}
variable {G : Grammar h N obs}

structure AdditiveSize (ops : Set (TypedOp O B h)) where
  size : (i : S) → O i → Nat
  cost : TypedOp O B h → Nat
  add : ∀ f ∈ ops, ∀ xs,
    size f.out (f.eval xs) = cost f + ∑ j, size (f.arg j) (xs j)

namespace AdditiveSize
variable (A : AdditiveSize ops)

theorem slice {f : TypedOp O B h} (hf : f ∈ ops) (j : Fin f.arity)
    (sib : (l : Fin f.arity) → l ≠ j → O (f.arg l)) (x : O (f.arg j))
    {τ : Nat} (hb : ∀ l hl, A.size (f.arg l) (sib l hl) ≤ τ) :
    A.size f.out (f.eval (splice j sib x)) ≤
      A.size (f.arg j) x + (A.cost f + (f.arity - 1) * τ) := by
  classical
  rw [A.add f hf]
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin f.arity))
    (fun l => A.size (f.arg l) (splice j sib x l)) (Finset.mem_univ j)
  rw [← hsplit]
  simp only [splice_self]
  have hh : (∑ l ∈ Finset.univ.erase j, A.size (f.arg l) (splice j sib x l)) ≤
      (∑ _l ∈ Finset.univ.erase j, τ) := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    have hne := (Finset.mem_erase.mp hl).1
    simpa [hne] using hb l hne
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin] at hh
  omega

end AdditiveSize

namespace Grammar.Trace
theorem context_bound (A : AdditiveSize ops) (uses : G.Uses ops)
    (rep : (a : Sigma N) → O a.1) {τ r C : Nat}
    (hrep : ∀ a, A.size a.1 (rep a) ≤ τ)
    (hr : ∀ q ∈ G.rules, q.op.arity ≤ r)
    (hC : ∀ q ∈ G.rules, A.cost q.op ≤ C)
    {a : Sigma N} (p : G.Trace a) (x : O a.1) :
    A.size obs (p.context rep x) ≤ A.size a.1 x + p.len * (C + (r - 1) * τ) := by
  induction p with
  | start => simp [context, len]
  | child q hq j p ih =>
    let sib := fun l (_ : l ≠ j) => rep ⟨q.op.arg l, q.rhs l⟩
    have hl := A.slice (uses q hq) j sib x (fun i _ => hrep ⟨_, q.rhs i⟩)
    have hm := Nat.mul_le_mul_right τ (Nat.sub_le_sub_right (hr q hq) 1)
    have hf := hC q hq
    have hi := ih (q.op.eval (splice j sib x))
    change A.size obs (p.context rep (q.op.eval (splice j sib x))) ≤
      A.size q.op.out (q.op.eval (splice j sib x)) + p.len * (C + (r - 1) * τ) at hi
    change A.size obs (p.context rep (q.op.eval (splice j sib x))) ≤
      A.size (q.op.arg j) x + (p.len + 1) * (C + (r - 1) * τ)
    rw [Nat.add_mul, Nat.one_mul]
    omega
end Grammar.Trace

namespace SamplePlan
variable (P : SamplePlan ops G) (A : AdditiveSize ops)
variable {τ r C : Nat}
variable (hrep : ∀ a, A.size a.1 (P.rep a) ≤ τ)
variable (hr : ∀ q ∈ G.rules, q.op.arity ≤ r)
variable (hC : ∀ q ∈ G.rules, A.cost q.op ≤ C)

include hrep hr hC in
theorem rule_value_bound {q : Rule h N} (hq : q ∈ G.rules) :
    A.size q.op.out (q.op.eval (P.operands q)) ≤ C + r * τ := by
  rw [A.add q.op (P.uses q hq)]
  have hh : (∑ j, A.size (q.op.arg j) (P.operands q j)) ≤ ∑ _j : Fin q.op.arity, τ :=
    Finset.sum_le_sum (fun j _ => hrep ⟨_, q.rhs j⟩)
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hh
  exact Nat.add_le_add (hC q hq) (hh.trans (Nat.mul_le_mul_right τ (hr q hq)))

theorem path_factor {N₀ : Nat} (p : Nat) (hlen : p + 1 ≤ N₀) :
    (C + r * τ) + p * (C + (r - 1) * τ) ≤ N₀ * (C + r * τ) := by
  have hmono : C + (r - 1) * τ ≤ C + r * τ :=
    Nat.add_le_add_left (Nat.mul_le_mul_right τ (Nat.sub_le r 1)) C
  calc
    _ ≤ (C + r * τ) + p * (C + r * τ) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left p hmono) _
    _ = (p + 1) * (C + r * τ) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hlen

variable [Fintype (Sigma N)]

include hrep hr hC in
/-- For positive rule arity, a representative cost is ≤ r τ.
    The nullary case only needs the separate bound τ ≤ C. -/
theorem sample_value_bound (hzero : r = 0 → τ ≤ C)
    {x : O obs} (hx : x ∈ P.data) :
    A.size obs x ≤ Fintype.card (Sigma N) * (C + r * τ) := by
  rcases hx with ⟨a, rfl⟩ | ⟨q, hq, rfl⟩
  · have hbase : A.size a.1 (P.rep a) ≤ C + r * τ := by
      by_cases hz : r = 0
      · simpa [hz] using (hrep a).trans (hzero hz)
      · exact (hrep a).trans (by
          have hm := Nat.mul_le_mul_right τ (show 1 ≤ r by omega)
          simp only [Nat.one_mul] at hm
          omega)
    exact ((P.path a).context_bound A P.uses P.rep hrep hr hC (P.rep a)).trans
      ((Nat.add_le_add_right hbase _).trans
        (path_factor _ ((P.path a).length_bound (P.shortest a))))
  · let a : Sigma N := ⟨q.op.out, q.lhs⟩
    exact ((P.path a).context_bound A P.uses P.rep hrep hr hC (q.op.eval (P.operands q))).trans
      ((Nat.add_le_add_right (P.rule_value_bound A hrep hr hC hq) _).trans
        (path_factor _ ((P.path a).length_bound (P.shortest a))))

end SamplePlan
end P11
