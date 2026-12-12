import P11.ExecutableWordInventory
import P11.SaturationProbes

/-! Compose the metered chart bound with the size of the text prefix
used by the executable word learner. Only clause visits are
counted, not execution time of all Lean operations. -/
namespace P11.FixedTyping.DirectWordRec

open FreeMonoid NullableBinaryCFG P11.Saturation

variable {A M : Type*} [Fintype A] [DecidableEq A] [Monoid M] [DecidableEq M]

local instance : DecidableEq (FreeMonoid A) := wordListDecEq

/-- Counts clause visits in the saturation phase of this query.
It deliberately does not count the cost of building the table. -/
def queryClauseVisits (s : FreeMonoid A →* M) (D : Finset (List A)) (w : List A) : ℕ :=
  let R := wordTable s D
  (closeVisits (R.spanClauses w) (Fintype.card (RuleTable.SpanCell (WordName D) w)) ∅).2

theorem queryClauseVisits_bound (s : FreeMonoid A →* M) (D : Finset (List A)) (w : List A) :
    queryClauseVisits s D w ≤
      (Fintype.card A+3)*(evidenceLength D+w.length+2)^13 := by
  let n := evidenceLength D+w.length+2
  obtain ⟨hU,hR⟩ := wordMembership_inventory s D w
  change _ ≤ (Fintype.card A+3)*n^13
  unfold queryClauseVisits
  exact (closeVisits_count _ _ _).trans ((Nat.mul_le_mul hU hR).trans_eq
    (by rw [← Nat.mul_assoc,Nat.mul_comm (n^4),Nat.mul_assoc,← pow_add]))

omit [Fintype A] in
private theorem evidenceLength_toFinset (D : Finset (FreeMonoid A)) :
    evidenceLength (D.image FreeMonoid.toList) = ∑ w ∈ D, (w.length+1) := by
  unfold evidenceLength
  rw [Finset.sum_image (fun _ _ _ _ h => FreeMonoid.toList.injective h)]
  rfl

omit [Fintype A] in
private theorem sum_distinct_le (σ : List (FreeMonoid A)) :
    (∑ w ∈ σ.toFinset, (w.length+1)) ≤ (σ.map fun w => w.length+1).sum := by
  induction σ with
  | nil => simp
  | cons a σ ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hm : a ∈ σ.toFinset
    · rw [Finset.insert_eq_of_mem hm]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hm]
      exact Nat.add_le_add_left ih _

/-- A rejection check within a learner update uses at most degree
13 clause visits in the total manuscript evidence cost, including
the arriving word. The bound is for the verified reference meter. -/
theorem updateClauseVisits_bound (s : FreeMonoid A →* M)
    (σ : List (FreeMonoid A)) (w : FreeMonoid A) :
    queryClauseVisits s ((executableMachine s).hyp σ |>.image FreeMonoid.toList) w.toList ≤
      (Fintype.card A+3)*((σ.map fun x => x.length+1).sum+w.length+2)^13 := by
  let D := (executableMachine s).hyp σ
  have hD : D ⊆ σ.toFinset := by
    have h := (executableMachine s).run_code_subset σ
    rw [P11.TextLearner.Machine.run_seen] at h
    exact h
  have hlen : evidenceLength (D.image FreeMonoid.toList) ≤ (σ.map fun x => x.length+1).sum := by
    rw [evidenceLength_toFinset]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => Nat.zero_le _)).trans
      (sum_distinct_le σ)
  exact (queryClauseVisits_bound s _ _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right hlen _) _) _))

end P11.FixedTyping.DirectWordRec
