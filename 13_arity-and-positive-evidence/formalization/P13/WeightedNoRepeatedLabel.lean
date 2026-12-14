import P13.WeightedDerivationTable
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An optimal finite weighted derivation (ties broken by number
of nodes) never needs to repeat a label on a branch. Unlike the
annotated-yield lemma, this only preserves the literal cost bound:
the accepted word itself may change. -/
namespace P13.WeightedDerivation

open scoped BigOperators

variable {n : ℕ} {rs : Finset (Rule (Fin n))}

def Tree.replace {r : Rule (Fin n)} (hr : r∈rs)
    (kids : ∀ i : Fin r.child.length, Tree rs (r.child.get i))
    (i : Fin r.child.length) (b : Tree rs (r.child.get i)) : Tree rs r.head :=
  .node r hr (Function.update kids i b)

theorem update_sum {r : Rule (Fin n)}
    (kids : ∀ i : Fin r.child.length, Tree rs (r.child.get i))
    (i : Fin r.child.length) (b : Tree rs (r.child.get i))
    (size : ∀ {q}, Tree rs q → ℕ) :
    (∑ j, size (Function.update kids i b j)) + size (kids i) =
      (∑ j, size (kids j)) + size b := by
  let E := (Finset.univ : Finset (Fin r.child.length))
  have he1 := Finset.sum_erase_add E (fun j => size (Function.update kids i b j))
    (Finset.mem_univ i)
  have he2 := Finset.sum_erase_add E (fun j => size (kids j)) (Finset.mem_univ i)
  have hsame : ∑ j ∈ E.erase i, size (Function.update kids i b j) =
      ∑ j ∈ E.erase i, size (kids j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [Function.update_self,hsame] at he1
  change (∑ j ∈ E.erase i, size (kids j)) + size (kids i) =
    (∑ j ∈ E, size (kids j)) at he2
  change (∑ j ∈ E, size (Function.update kids i b j)) + size (kids i) =
    (∑ j ∈ E, size (kids j)) + size b
  omega

theorem Tree.replace_improves {r : Rule (Fin n)} (hr : r∈rs)
    (kids : ∀ i : Fin r.child.length, Tree rs (r.child.get i))
    (i : Fin r.child.length) (b : Tree rs (r.child.get i))
    (hC : Tree.cost rs b ≤ Tree.cost rs (kids i))
    (hN : Tree.nodes rs b < Tree.nodes rs (kids i)) :
    Tree.cost rs (Tree.replace hr kids i b) ≤ Tree.cost rs (.node r hr kids) ∧
      Tree.nodes rs (Tree.replace hr kids i b) < Tree.nodes rs (.node r hr kids) := by
  have a := update_sum kids i b (Tree.cost rs)
  have d := update_sum kids i b (Tree.nodes rs)
  simp only [Tree.replace,Tree.cost,Tree.nodes]
  exact ⟨by omega,by omega⟩

theorem child_cost {r : Rule (Fin n)} (hr : r∈rs)
    (kids : ∀ i : Fin r.child.length, Tree rs (r.child.get i))
    (i : Fin r.child.length) : Tree.cost rs (kids i) ≤ Tree.cost rs (.node r hr kids) := by
  change _ ≤ r.literalCost + ∑ j, Tree.cost rs (kids j)
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (Tree.cost rs (kids j)))
    (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

theorem child_nodes {r : Rule (Fin n)} (hr : r∈rs)
    (kids : ∀ i : Fin r.child.length, Tree rs (r.child.get i))
    (i : Fin r.child.length) : Tree.nodes rs (kids i) < Tree.nodes rs (.node r hr kids) := by
  have hSum := Finset.single_le_sum (f:=fun j => Tree.nodes rs (kids j))
    (fun j _ => Nat.zero_le (Tree.nodes rs (kids j))) (Finset.mem_univ i)
  change Tree.nodes rs (kids i) ≤ ∑ j, Tree.nodes rs (kids j) at hSum
  change _ < 1 + ∑ j, Tree.nodes rs (kids j)
  omega

inductive Route : ∀ {q}, Tree rs q → List (Fin n) → Prop
  | root {q} (t : Tree rs q) : Route t [q]
  | down {r : Rule (Fin n)} {hr : r∈rs}
      {kids : ∀ i : Fin r.child.length, Tree rs (r.child.get i)}
      (i : Fin r.child.length) {ls : List (Fin n)} (sub : Route (kids i) ls) :
      Route (.node r hr kids) (r.head::ls)

theorem Route.find {q} {t : Tree rs q} {ls : List (Fin n)}
    (h : Route t ls) {q' : Fin n} (hm : q'∈ls) :
    ∃ a : Tree rs q', Tree.cost rs a≤Tree.cost rs t ∧ Tree.nodes rs a≤Tree.nodes rs t := by
  induction h with
  | root t =>
    have he := List.mem_singleton.mp hm
    subst q'
    exact ⟨t,le_rfl,le_rfl⟩
  | @down r hr kids i ys sub ih =>
    rcases List.mem_cons.mp hm with he|hm
    · subst q'
      exact ⟨.node r hr kids,le_rfl,le_rfl⟩
    · obtain ⟨a,hC,hN⟩ := ih hm
      exact ⟨a,hC.trans (child_cost hr kids i),hN.trans (child_nodes hr kids i).le⟩

theorem Route.improves {q} {t : Tree rs q} {ls : List (Fin n)}
    (h : Route t ls) (hDup : ¬ls.Nodup) :
    ∃ a : Tree rs q, Tree.cost rs a≤Tree.cost rs t ∧ Tree.nodes rs a<Tree.nodes rs t := by
  induction h with
  | root t => exact (hDup (List.nodup_singleton _)).elim
  | @down r hr kids i ys sub ih =>
    by_cases hm : r.head ∈ ys
    · obtain ⟨b,hC,hN⟩ := sub.find hm
      exact ⟨b,hC.trans (child_cost hr kids i),hN.trans_lt (child_nodes hr kids i)⟩
    · obtain ⟨b,hC,hN⟩ := ih (fun hN => hDup (List.nodup_cons.mpr ⟨hm,hN⟩))
      exact ⟨Tree.replace hr kids i b,Tree.replace_improves hr kids i b hC hN⟩

theorem fits_of_route_bound {q} (t : Tree rs q) (h : ℕ)
    (bound : ∀ l, Route t l → l.length ≤ h) : Fits rs h t := by
  induction t generalizing h with
  | node r hr kids ih =>
    cases h with
    | zero =>
      have hh := bound [_] (.root (.node r hr kids))
      simp at hh
    | succ h =>
      refine .node (fun i => ih i h (fun l hL => ?_))
      have hB := bound (_::l) (.down i hL)
      simpa only [List.length_cons,Nat.add_le_add_iff_right] using hB

theorem shortest_fits {q : Fin n} (B : ℕ) (w : Tree rs q) (hw : Tree.cost rs w≤B) :
    ∃ t : Tree rs q, Fits rs n t ∧ Tree.cost rs t ≤ B := by
  classical
  let P (m : ℕ) := ∃ a : Tree rs q, Tree.cost rs a ≤ B ∧ Tree.nodes rs a = m
  have hP : ∃ m, P m := ⟨Tree.nodes rs w,w,hw,rfl⟩
  obtain ⟨t,hC,hN⟩ := Nat.find_spec hP
  refine ⟨t,fits_of_route_bound t n (fun ls hL => ?_),hC⟩
  have hn : ls.Nodup := by
    by_contra hb
    obtain ⟨a,hA,hNum⟩ := hL.improves hb
    have hmin := Nat.find_min' hP (show P (Tree.nodes rs a) from ⟨a,hA.trans hC,rfl⟩)
    omega
  calc
    ls.length = ls.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

theorem solve_complete (rs : Finset (Rule (Fin n))) (q : Fin n) (B : ℕ) :
    (solve rs n).get q ≤ liftCost B ↔ ∃ w : Tree rs q,Tree.cost rs w≤B := by
  rw [fits_iff]
  exact ⟨fun ⟨w,_,hw⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => shortest_fits B w hw⟩

end P13.WeightedDerivation
