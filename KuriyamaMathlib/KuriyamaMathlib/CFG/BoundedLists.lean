import KuriyamaMathlib.CFG.FinitePresentations

/-! Bounded lists over a finite alphabet. A generic finite rule
presentation follows from any uniform bound on RHS length. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {β : Type u}

noncomputable def boundedLists [Fintype β] : Nat → Finset (List β)
  | 0 => {[]}
  | n+1 => by
    classical
    exact insert [] ((Finset.univ : Finset β).biUnion
      (fun a => (boundedLists n).image (List.cons a)))

theorem boundedLists_mem [Fintype β] (n : Nat) (w : List β) :
    w ∈ boundedLists n ↔ w.length ≤ n := by
  classical
  induction n generalizing w with
  | zero =>
    cases w <;> simp [boundedLists]
  | succ n ih =>
    cases w with
    | nil => simp [boundedLists]
    | cons a w =>
      constructor
      · intro h
        rw [boundedLists] at h
        rcases Finset.mem_insert.mp h with h | h
        · cases h
        · obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp h
          obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hb
          obtain ⟨hab,hvw⟩ := List.cons.inj he
          subst v
          exact Nat.succ_le_succ ((ih w).mp hv)
      · intro h
        rw [boundedLists]
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
          Finset.mem_image.mpr ⟨w,(ih w).mpr (Nat.le_of_succ_le_succ h),rfl⟩⟩

theorem finiteRulePresentation_of_rhs_bound {α : Type u} {N : Type v}
    [Fintype α] [Fintype N] (R : MixedRules N α) (b : Nat)
    (hb : ∀ A rhs, R A rhs → rhs.length ≤ b) :
    FiniteRulePresentation R := by
  classical
  apply finiteRulePresentation_of_cover R
    ((Finset.univ : Finset N).product (boundedLists b))
  intro A rhs hr
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(boundedLists_mem b rhs).mpr (hb A rhs hr)⟩

end KuriyamaMathlib
