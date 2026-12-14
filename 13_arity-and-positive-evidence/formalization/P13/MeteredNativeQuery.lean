import P13.MeteredChartKernel
import P13.MCFGChartBounds

/-! Certified list-cell debit for the actual native query chart once
its finite rule-instance table has been enumerated. Building that
list and comparing explicit string-bearing entries are separate. -/
namespace P13.MCFG.QueryChart
open P11.FixedTyping P13.Lower P13.FiniteRuleChart.Metered P11.WordWork

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
variable (G : CountedMCFG A N) (w : Word A)
local instance queryMeterWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def meterFill (rules : List (FiniteRuleChart.Rule (Entry G w))) : Work Bool :=
  if hw : w=1 then ⟨false,1⟩ else
    let chart := runList rules (chartSpace G w).card
    let ans := scan chart.value (rootEntry G w hw)
    ⟨ans.value,chart.steps+ans.steps+1⟩

theorem meterFill_correct (rules : List (FiniteRuleChart.Rule (Entry G w)))
    (hRules : rules.toFinset=table G w) :
    (meterFill G w rules).value=true ↔ w∈G.lang := by
  apply Iff.trans _ (correct G w)
  unfold meterFill accepts
  by_cases hw : w=1
  · simp [hw]
  · rw [dif_neg hw,dif_neg hw]
    dsimp only
    rw [scan_exact,←List.mem_toFinset,runList_eq,hRules]
    simp [FiniteRuleChart.decideDerivable,FiniteRuleChart.limited]

def fillBudget (v m R : ℕ) : ℕ :=
  2+v*(2+m*((R+1)*(v+2)+3))+(v+1)

omit [Fintype N] in
theorem emitted_rank {e : FiniteRuleChart.Rule (Entry G w)} (he : e∈table G w)
    {R : ℕ} (hR : G.RuleRankLE R) : e.inputs.length≤R := by
  obtain ⟨r,hr,xs,hq,rfl⟩ := (table_exact G w).mp he
  change (List.ofFn _).length≤R
  rw [List.length_ofFn]
  exact hR r.1 r.2 ((G.exactRules r).mp hr)

theorem meterFill_charge (rules : List (FiniteRuleChart.Rule (Entry G w)))
    (hRules : rules.toFinset=table G w) (hN : rules.Nodup) {R : ℕ}
    (hR : G.RuleRankLE R) :
    (meterFill G w rules).steps≤fillBudget (chartSpace G w).card (table G w).card R := by
  unfold meterFill
  split
  · change 1≤fillBudget _ _ _
    unfold fillBudget
    omega
  · rename_i hw
    let U := chartSpace G w
    have hU : ∀ r∈rules,r.head∈U := fun _ _ => Finset.mem_univ _
    have hL : ∀ r∈rules,r.inputs.length≤R := by
      intro r hr
      exact emitted_rank G w (hRules ▸ List.mem_toFinset.mpr hr) hR
    let chart := runList rules U.card
    have hc := runList_charge U rules R hU hL U.card
    have hm : chart.value.toFinset⊆U := by
      change (runList rules U.card).value.toFinset⊆U
      rw [runList_eq]
      exact FiniteRuleChart.run_subset U _ (fun r hr => hU r (List.mem_toFinset.mp hr)) _
    have hv : chart.value.length≤U.card := (List.toFinset_card_of_nodup (runList_nodup rules U.card)).symm.trans_le
      (Finset.card_le_card hm)
    have hCount : rules.length=(table G w).card := (List.toFinset_card_of_nodup hN).symm.trans
      (congrArg Finset.card hRules)
    change chart.steps+(scan chart.value (rootEntry G w hw)).steps+1≤_
    rw [scan_charge]
    change 1+U.card*(2+rules.length*((R+1)*(U.card+2)+3)) ≥ chart.steps at hc
    rw [hCount] at hc
    unfold fillBudget
    exact (Nat.add_le_add_right (Nat.add_le_add hc (Nat.add_le_add_right hv 1)) 1).trans_eq (by
      change 1+U.card*(2+(table G w).card*((R+1)*(U.card+2)+3))+(U.card+1)+1=
        2+U.card*(2+(table G w).card*((R+1)*(U.card+2)+3))+(U.card+1)
      omega)

theorem fillBudget_mono {v v' m m' R R' : ℕ} (hv : v≤v') (hm : m≤m') (hR : R≤R') :
    fillBudget v m R≤fillBudget v' m' R' := by
  unfold fillBudget
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul hv ?_) _)
    (Nat.add_le_add_right hv 1)
  apply Nat.add_le_add_left _ 2
  apply Nat.mul_le_mul hm
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hR 1) (Nat.add_le_add_right hv 2)) 3

theorem meterFill_polynomial (rules : List (FiniteRuleChart.Rule (Entry G w)))
    (hRules : rules.toFinset=table G w) (hN : rules.Nodup) {f R : ℕ}
    (hF : ∀ X, G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (meterFill G w rules).steps≤fillBudget (G.g*(w.length+1)^(2*f))
      (G.g*(w.length+1)^(2*f*R)) R := by
  exact (meterFill_charge G w rules hRules hN hR).trans
    (fillBudget_mono ((entry_count G w f hF).trans (Nat.mul_le_mul_right _ G.card_le))
      (table_count G w f R hF hR) le_rfl)

end P13.MCFG.QueryChart
