import P13.FanOneProjectionLift

/-! Size bounds for arbitrary finite, exactly counted MCFGs, and for
the fan-out-one projection used in the one-hole positive direction. -/
namespace P13.Lower.CountedMCFG
open P13.MCFG P13.MCFG.FanOne

variable {A N : Type*} [Fintype N] (G : CountedMCFG A N)

theorem card_le : Fintype.card N≤G.g :=
  (Nat.le_add_right ..).trans (le_max_right ..)

theorem rank_le : G.RuleRankLE G.g := by
  classical
  intro X r hr
  have hm : (⟨X,r⟩ : RuleId G.grammar) ∈ G.ruleTable := (G.exactRules _).mpr hr
  have h := Finset.single_le_sum (f:=fun r : RuleId G.grammar => ruleCost r) (fun _ _ => Nat.zero_le _) hm
  have hc : r.rank ≤ ruleCost (H:=G.grammar) ⟨X,r⟩ := by change r.rank ≤ 1+r.rank+_+_; omega
  apply (hc.trans h).trans
  exact (Nat.le_add_left ..).trans (le_max_right ..)

end P13.Lower.CountedMCFG

namespace P13.MCFG.FanOneProjection
open P11.FixedTyping P13.Lower P13.MCFG.FanOne

variable {A N : Type*} [Fintype N] (G : CountedMCFG A N)
variable (hFan : ∀ X, G.grammar.fan X=1)

private theorem pieces_count {k : ℕ} {arity : Fin k → ℕ} (ps : List (Symbol A arity)) :
    ps.length=letters ps+(readVars ps).length := by
  induction ps with
  | nil => rfl
  | cons a p ih =>
    cases a <;> simp only [letters,readVars,List.length_cons] at * <;> omega

theorem cfg_size : (cfg G hFan).presentationSize≤G.g := by
  classical
  let f (r : RuleId G.grammar) : N × List (A⊕N) := (r.1,rhs G hFan r)
  have h : (∑ r∈G.ruleTable.image f,(r.2.length+1))≤∑ r∈G.ruleTable,ruleCost r := by
    calc
      _ ≤ ∑ r∈G.ruleTable,((f r).2.length+1) :=
        Finset.sum_image_le_of_nonneg (f:=fun (q : N × List (A⊕N)) => q.2.length+1) (fun _ _ => Nat.zero_le _)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        simp only [f,rhs,List.length_map,ruleCost,flatten_eq_row G hFan]
        have hc := pieces_count (row G hFan r.2)
        omega
  change (∑ r∈G.ruleTable.image f,(r.2.length+1)) ≤ _
  exact h.trans ((Nat.le_add_left ..).trans (le_max_right ..))

end P13.MCFG.FanOneProjection
