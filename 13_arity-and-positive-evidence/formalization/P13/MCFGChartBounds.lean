import P13.MCFGQueryChart
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Concrete sizes of the finite chart and rule-instance table.
At a fixed fan-out and rank cap, the number of slots and tested
combinations is polynomial. This is a counting model, not a
wall-clock or implementation-level bit complexity claim. -/
namespace P13.MCFG.QueryChart
open P11.FixedTyping P13.Lower P13.MCFG.FanOne

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
variable (G : CountedMCFG A N) (w : Word A)

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [DecidableEq N] [Fintype N] in
theorem choice_count (f : ℕ) (hf : ∀ X, G.grammar.fan X≤f)
    (r : RuleId G.grammar) :
    Fintype.card (Choice G w r)≤(w.length+1)^(2*f*r.2.rank) := by
  rw [Fintype.card_pi,pow_mul]
  refine (Finset.prod_le_pow_card _ _ _ (fun i _ => ?_)).trans_eq (by rw [Finset.card_univ,Fintype.card_fin])
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact (Nat.pow_le_pow_left (piece_card w) _).trans
    (Nat.pow_le_pow_right (pow_pos (Nat.succ_pos _) _) (hf (r.2.child i)))

omit [Fintype N] in
theorem oneTable_count (f : ℕ) (hf : ∀ X, G.grammar.fan X≤f)
    (r : RuleId G.grammar) : (oneTable G w r).card≤(w.length+1)^(2*f*r.2.rank) := by
  unfold oneTable
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  exact (Finset.card_filter_le ..).trans (Finset.card_univ.le.trans (choice_count G w f hf r))

omit [DecidableEq A] [DecidableEq N] in
theorem original_rules_le : G.ruleTable.card≤G.g := by
  have h : (∑ _ ∈ G.ruleTable, (1 : ℕ))≤∑ r∈G.ruleTable,ruleCost r := by
    apply Finset.sum_le_sum
    intro r _
    unfold ruleCost
    omega
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h.trans ((Nat.le_add_left ..).trans (le_max_right ..))

theorem table_count (f R : ℕ) (hf : ∀ X, G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (table G w).card≤G.g*(w.length+1)^(2*f*R) := by
  unfold table
  calc
    _ ≤ ∑ r∈G.ruleTable,(oneTable G w r).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ G.ruleTable,(w.length+1)^(2*f*R) := by
      apply Finset.sum_le_sum
      intro r hr
      exact (oneTable_count G w f hf r).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
        (Nat.mul_le_mul_left _ (hR _ _ ((G.exactRules r).mp hr))))
    _ = G.ruleTable.card*(w.length+1)^(2*f*R) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (original_rules_le G)

theorem chart_pass_rule_tests (f R : ℕ)
    (hf : ∀ X, G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (chartSpace G w).card*(table G w).card≤G.g^2*(w.length+1)^(2*f*(R+1)) := by
  have h := Nat.mul_le_mul (entry_count G w f hf) (table_count G w f R hf hR)
  refine h.trans ?_
  have ha := G.card_le
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)).trans_eq
  rw [Nat.mul_add, Nat.mul_one,pow_add,pow_two G.g]
  ac_rfl

end P13.MCFG.QueryChart
