import P10.Paths
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace P10
open scoped BigOperators

def Term.bigNodes {S : Signature} (threshold : Nat) : Term S → Nat
  | .node f cs =>
    if threshold < (Term.node f cs).nodes
    then 1 + ∑ i, (cs i).bigNodes threshold
    else 0

def Term.bigLeaves {S : Signature} (threshold : Nat) : Term S → Nat
  | .node f cs =>
    if threshold < (Term.node f cs).nodes
    then max 1 (∑ i, (cs i).bigLeaves threshold)
    else 0

def Term.ArityLe {S : Signature} (r : Nat) : Term S → Prop
  | .node f cs => S.arity f ≤ r ∧ ∀ i, (cs i).ArityLe r

theorem Term.nodes_node {S : Signature} (f : S.Symbol)
    (cs : Fin (S.arity f) → Term S) :
    (Term.node f cs).nodes = 1 + ∑ i, (cs i).nodes := by
  simp [Term.nodes, List.sum_ofFn]

theorem Term.nodes_child_lt {S : Signature} (f : S.Symbol)
    (cs : Fin (S.arity f) → Term S) (j : Fin (S.arity f)) :
    (cs j).nodes < (Term.node f cs).nodes := by
  rw [nodes_node]
  have h : (cs j).nodes ≤ ∑ i, (cs i).nodes :=
    Finset.single_le_sum (f := fun i => (cs i).nodes) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

private theorem le_maxFold_of_mem (l : List Nat) {n : Nat} (hn : n ∈ l) :
    n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hn
  | cons k ks ih =>
    rcases List.mem_cons.mp hn with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

theorem Term.height_child_le {S : Signature} (f : S.Symbol)
    (cs : Fin (S.arity f) → Term S) (j : Fin (S.arity f)) :
    (cs j).height ≤ (List.ofFn fun i => (cs i).height).foldr max 0 :=
  le_maxFold_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

-- A small root has no big descendant by nodes_child_lt. The recurrence
-- counts the connected subtree of big nodes and its frontier leaves.
theorem Term.bigNodes_le_height_mul_bigLeaves {S : Signature} (threshold : Nat)
    (t : Term S) : t.bigNodes threshold ≤ t.height * t.bigLeaves threshold := by
  induction t with
  | node f cs ih =>
    by_cases h : threshold < (Term.node f cs).nodes
    · simp only [Term.bigNodes, Term.bigLeaves, h, if_true, Term.height]
      let H := (List.ofFn fun i => (cs i).height).foldr max 0
      let W := ∑ i, (cs i).bigLeaves threshold
      have hs : (∑ i, (cs i).bigNodes threshold) ≤ H * W := by
        rw [show H * W = ∑ i, H * (cs i).bigLeaves threshold from Finset.mul_sum ..]
        exact Finset.sum_le_sum fun i _ => (ih i).trans
          (Nat.mul_le_mul_right _ (Term.height_child_le f cs i))
      have hb := Nat.mul_le_mul_left H (le_max_right 1 W)
      have hc := le_max_left 1 W
      have hd : (1 + H) * max 1 W = max 1 W + H * max 1 W := by
        rw [Nat.add_mul, Nat.one_mul]
      change 1 + (∑ i, (cs i).bigNodes threshold) ≤ (1 + H) * max 1 W
      omega
    · simp [Term.bigNodes, h]

theorem Term.nodes_le_threshold_add_bigNodes {S : Signature} (threshold r : Nat)
    (hr : 1 ≤ r) (t : Term S) (ht : t.ArityLe r) :
    t.nodes ≤ threshold + (1 + (r - 1) * threshold) * t.bigNodes threshold := by
  let C := 1 + (r - 1) * threshold
  change t.nodes ≤ threshold + C * t.bigNodes threshold
  induction t with
  | node f cs ih =>
    obtain ⟨hf,hcs⟩ := ht
    by_cases h : threshold < (Term.node f cs).nodes
    · have hs : (∑ i, (cs i).nodes) ≤ S.arity f * threshold +
          C * (∑ i, (cs i).bigNodes threshold) := by
        calc
          _ ≤ ∑ i, (threshold + C * (cs i).bigNodes threshold) :=
            Finset.sum_le_sum fun i _ => ih i (hcs i)
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Nat.mul_comm]
      have hk : S.arity f * threshold ≤ threshold + (r-1)*threshold := by
        calc
          _ ≤ r * threshold := Nat.mul_le_mul_right _ hf
          _ = _ := by
            simpa only [Nat.add_mul, Nat.one_mul] using
              congrArg (fun n => n * threshold) (show r = 1+(r-1) by omega)
      have hc : C * (1 + ∑ i, (cs i).bigNodes threshold) =
          C + C * (∑ i, (cs i).bigNodes threshold) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [Term.nodes_node]
      simp only [Term.bigNodes, h, if_true]
      dsimp only [C] at hs hc ⊢
      omega
    · simpa [Term.bigNodes, h] using Nat.le_of_not_gt h

theorem Term.nodes_le_bigLeaves_bound {S : Signature} (threshold r : Nat)
    (hr : 1 ≤ r) (t : Term S) (ht : t.ArityLe r) :
    t.nodes ≤ threshold + t.bigLeaves threshold * t.height * (1 + (r-1)*threshold) := by
  have h₁ := t.nodes_le_threshold_add_bigNodes threshold r hr ht
  have h₂ := t.bigNodes_le_height_mul_bigLeaves threshold
  have h₃ := Nat.mul_le_mul_left (1 + (r-1)*threshold) h₂
  exact h₁.trans (Nat.add_le_add_left (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h₃) _)

theorem RTG.Derives.arityLe {S : Signature} {g : RTG S Q}
    {q : Q} {t : Term S} {r : Nat} (h : g.Derives q t)
    (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) : t.ArityLe r := by
  induction h with
  | node hroot _ ih => exact ⟨hr _ _ _ hroot, ih⟩

theorem RTG.typedMinimal_nodes_bound {S : Signature} {g : RTG S Q} {a : Algebra S A}
    [Fintype Q] [Fintype A] {q : Q} {t : Term S} {threshold r : Nat}
    (h : g.Derives q t) (hmin : g.TypedMinimal a q t)
    (hpos : 1 ≤ r) (hr : ∀ q f qs, g.rule q f qs → S.arity f ≤ r) :
    t.nodes ≤ threshold + t.bigLeaves threshold * (g.realizedPairs a).card *
      (1 + (r-1)*threshold) := by
  have hh := g.height_le_realizedPairs h hmin
  exact (t.nodes_le_bigLeaves_bound threshold r hpos (h.arityLe hr)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)) _)

end P10
