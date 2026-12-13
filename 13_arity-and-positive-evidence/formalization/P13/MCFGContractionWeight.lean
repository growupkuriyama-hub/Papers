import P13.MCFGPureUnary
import Mathlib.Algebra.BigOperators.Fin

/-! The numerical invariants used when comparing an annotated subtree
to a descendant. Equal weight forces each bypassed rule to be pure
unary; the separate good-rule lemma supplies its ordered identity. -/
namespace P13.MCFG.Tree

open P11.FixedTyping

universe u v
variable {A : Type u} {N : Type v} {G : Grammar A N} {X : N}

def weight (a : Tree G X) : ℕ := TupleContext.totalLength a.eval

theorem weight_positive (a : Tree G X) : 0<a.weight := by
  let j : Fin (G.fan X) := ⟨0,G.fan_pos X⟩
  have hi : 0 < (a.eval j).val.length := Nat.pos_of_ne_zero
    (fun h => (a.eval j).property (FreeMonoid.length_eq_zero.mp h))
  have hm : (a.eval j).val.length ∈ List.ofFn (fun i => (a.eval i).val.length) :=
    List.mem_ofFn.mpr ⟨j,rfl⟩
  exact hi.trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm)

theorem child_weight_le (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (j : Fin r.rank) :
    (kids j).weight ≤ (Tree.node r hr kids).weight := by
  change (kids j).weight ≤ TupleContext.totalLength (Tree.node r hr kids).eval
  rw [node_weight,List.sum_ofFn]
  have hi : (kids j).weight ≤ (∑ i, (kids i).weight) :=
    Finset.single_le_sum (f:=fun i : Fin r.rank => (kids i).weight)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact hi.trans (Nat.le_add_left _ _)

theorem child_nodes_lt (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (j : Fin r.rank) :
    (kids j).nodes < (Tree.node r hr kids).nodes := by
  have hm : (kids j).nodes ∈ List.ofFn (fun i => (kids i).nodes) :=
    List.mem_ofFn.mpr ⟨j,rfl⟩
  have h := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
  change (kids j).nodes < 1+(List.ofFn fun i => (kids i).nodes).sum
  omega

theorem equal_child_forces_pure_unary (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (j : Fin r.rank)
    (h : (kids j).weight = (Tree.node r hr kids).weight) :
    r.rank=1 ∧ letters (List.ofFn r.template.body).flatten=0 := by
  let cost (i : Fin r.rank) := (kids i).weight
  let lit := letters (List.ofFn r.template.body).flatten
  have hsum : cost j = lit + ∑ i, cost i := by
    have hw := node_weight r hr kids
    rw [List.sum_ofFn] at hw
    exact h.trans hw
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin r.rank)) cost (Finset.mem_univ j)
  rw [←he] at hsum
  have hz : ∑ i ∈ (Finset.univ : Finset (Fin r.rank)).erase j, cost i = 0 := by omega
  have hs (i : Fin r.rank) : i=j := by
    by_contra hne
    have hmem : i ∈ (Finset.univ : Finset (Fin r.rank)).erase j :=
      Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩
    have hi : cost i ≤ _ := Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hmem
    have hp : 0<cost i := (kids i).weight_positive
    omega
  refine ⟨?_,by change lit=0; omega⟩
  by_contra hne
  have hj := j.isLt
  have hm : 1<r.rank := by omega
  let a : Fin r.rank := ⟨0,by omega⟩
  let b : Fin r.rank := ⟨1,hm⟩
  have hab := congrArg Fin.val ((hs a).trans (hs b).symm)
  simp only [a,b] at hab
  omega

private theorem transfer_const_arity {d e : ℕ} {arity : Fin 1 → ℕ}
    (hA : arity = fun _ => e) (r : Rule A d arity) (ho : r.Ordered) (hn : r.NonAdjacent)
    (hz : letters (List.ofFn r.body).flatten=0) (xs : (i : Fin 1) → Tuple A (arity i)) :
    ∃ h : d=arity 0, ∀ i : Fin d, r.eval xs i=xs 0 (Fin.cast h i) := by
  subst arity
  exact pure_unary_preserves_tuple r ho hn hz xs

/-- Numerical equality along one parent-child edge forces identical
tuples (up to the equality of fan-outs). No automaton assumption is
needed for this half of the contraction argument. -/
theorem equal_child_preserves_tuple (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (kids : (i : Fin r.rank) → Tree G (r.child i)) (j : Fin r.rank)
    (ho : r.template.Ordered) (hn : r.template.NonAdjacent)
    (h : (kids j).weight = (Tree.node r hr kids).weight) :
    ∃ hF : G.fan X = G.fan (r.child j),
      ∀ i, (Tree.node r hr kids).eval i = (kids j).eval (Fin.cast hF i) := by
  obtain ⟨hRank,hZero⟩ := equal_child_forces_pure_unary r hr kids j h
  cases r with
  | mk rank children body =>
    change rank=1 at hRank
    subst rank
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    have hA : (fun i : Fin 1 => G.fan (children i)) = fun _ => G.fan (children 0) := by
      funext i
      rw [Subsingleton.elim i 0]
    exact transfer_const_arity hA body ho hn hZero (fun i => (kids i).eval)

end P13.MCFG.Tree
