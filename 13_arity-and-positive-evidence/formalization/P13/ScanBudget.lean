import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! Bookkeeping for the aligned scan: the budget is the sum, over
block names, of the remaining multiplicity capped at three. -/
namespace P13.Scan

variable {B : Type*} [DecidableEq B]

private theorem split_at_count (a : B) (xs : List B) (m : ℕ)
    (hm : 0<m) (h : m≤xs.count a) :
    ∃ p q : List B, xs=p++a::q ∧ (a::q).count a=m := by
  induction xs with
  | nil => simp at h; omega
  | cons b xs ih =>
    by_cases hb : b=a
    · subst b
      by_cases he : (a::xs).count a=m
      · exact ⟨[],xs,rfl,he⟩
      have hh : m≤xs.count a := by simp only [List.count_cons_self] at h he; omega
      obtain ⟨p,q,hp,hq⟩ := ih hh
      exact ⟨a::p,q,congrArg (List.cons a) hp,hq⟩
    · have hh : m≤xs.count a := by rwa [List.count_cons_of_ne hb] at h
      obtain ⟨p,q,hp,hq⟩ := ih hh
      exact ⟨b::p,q,congrArg (List.cons b) hp,hq⟩

variable [Fintype B]

def budget (xs : List B) : ℕ := ∑ a : B, min 3 (xs.count a)

theorem budget_le (xs : List B) : budget xs≤3*Fintype.card B := by
  calc
    _ ≤ ∑ _ : B, (3 : ℕ) := Finset.sum_le_sum (fun _ _ => Nat.min_le_left _ _)
    _ = _ := by simp [Nat.mul_comm]

private theorem suffix_strict (a : B) (p xs : List B)
    (h : min 3 (xs.count a)<min 3 ((p++xs).count a)) :
    budget xs<budget (p++xs) := by
  unfold budget
  apply Finset.sum_lt_sum (fun b _ => ?_) ⟨a,Finset.mem_univ _,h⟩
  exact min_le_min_left _ (by rw [List.count_append]; omega)

/-- If the first block is rare, consume it. Otherwise retain exactly
its final two occurrences by advancing to the penultimate one. Both
choices use up at least one unit of the same uniform budget. -/
theorem scan_step (a : B) (xs : List B) :
    ((a::xs).count a<3 ∧ budget xs<budget (a::xs)) ∨
    ∃ X Y Z : List B, xs=X++a::(Y++a::Z) ∧
      (a::(Y++a::Z)).count a=2 ∧ budget (a::(Y++a::Z))<budget (a::xs) := by
  by_cases h : (a::xs).count a<3
  · left
    exact ⟨h,suffix_strict a [a] xs (by
      change min 3 (xs.count a)<min 3 ((a::xs).count a)
      simp only [List.count_cons_self] at h ⊢
      omega)⟩
  · right
    have h2 : 2≤xs.count a := by simp only [List.count_cons_self] at h; omega
    obtain ⟨X,q,hX,hq⟩ := split_at_count a xs 2 (by decide) h2
    have h1 : 1≤q.count a := by simp only [List.count_cons_self] at hq; omega
    obtain ⟨Y,Z,hY,_⟩ := split_at_count a q 1 (by decide) h1
    rw [hY] at hX hq
    refine ⟨X,Y,Z,hX,hq,?_⟩
    have ht : min 3 ((a::(Y++a::Z)).count a)<min 3 ((a::X++a::(Y++a::Z)).count a) := by
      rw [hq]
      change _<min 3 ((a::(X++a::(Y++a::Z))).count a)
      rw [←hX]
      omega
    rw [hX]
    exact suffix_strict a (a::X) (a::(Y++a::Z)) ht

end P13.Scan
