import P13.MeteredQueryAssembly
import P13.MeteredWeightedChart

/-! End-to-end metered native membership from a supplied rule roster,
including the emitted-rule list and character-level chart equality.
Fuel is the explicit polynomial upper bound, not the result of
constructing the full chart space. -/
namespace P13.MCFG.QueryChart

open P11.FixedTyping P13.Lower P13.FiniteRuleChart P11.WordWork
variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
variable (G : CountedMCFG A N) (w : Word A)
local instance : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def chartFuel (g n f : ℕ) := g*(n+1)^(2*f)

omit [DecidableEq N] in
theorem fuel_covers (f : ℕ) (hf : ∀ X,G.grammar.fan X≤f) :
    (chartSpace G w).card≤chartFuel (Fintype.card N) w.length f :=
  entry_count G w f hf

def runBudget (g n f R : ℕ) :=
  (1+chartFuel g n f*(2+g*rosterChoices n f R*((R+1)*(chartFuel g n f+2)+3))+
    (chartFuel g n f+1))*(entryBudget f n+1)+1

-- Reading the query length and the explicit finite label count,
-- computing the integer fuel, and constructing its root item.
def setupBudget (g n f : ℕ) := g+n+2*f+5

def query (roster : List (P13.MCFG.FanOne.RuleId G.grammar)) (f : ℕ) : Work Bool :=
  if hw : w=1 then ⟨false,1⟩ else
    (materialize G w roster).thenDo (fun rs =>
      let ch := Weighted.run (eqEntry G w) rs (chartFuel (Fintype.card N) w.length f)
      let final := ch.thenDo (fun D => Weighted.scan (eqEntry G w) D (rootEntry G w hw))
      ⟨final.value,final.steps+setupBudget (Fintype.card N) w.length f⟩)

theorem query_correct (roster : List (P13.MCFG.FanOne.RuleId G.grammar))
    (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) (f : ℕ) (hf : ∀ X,G.grammar.fan X≤f) :
    (query G w roster f).value=true ↔ w∈G.lang := by
  rw [←correct G w]
  unfold query accepts
  by_cases hw : w=1
  · simp [hw]
  · simp only [dif_neg hw,Work.thenDo,Weighted.scan_value _ (eqEntry_exact G w),
      Weighted.run_value _ (eqEntry_exact G w),Metered.scan_exact,←List.mem_toFinset,
      Metered.runList_eq,materialize_exact G w roster hr,decideDerivable,decide_eq_true_eq]
    have hU : ∀ r∈table G w,r.head∈chartSpace G w := fun _ _ => Finset.mem_univ _
    have hF := fuel_covers G w f hf
    constructor
    · intro hp
      exact limited_complete (chartSpace G w) (table G w) hU (run_sound _ _ _ hp)
    · intro hp
      exact (run_mono (table G w) hF) hp

theorem query_meter (roster : List (P13.MCFG.FanOne.RuleId G.grammar)) (hn : roster.Nodup)
    (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) (f R : ℕ)
    (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (query G w roster f).steps≤materializeBudget G.g w.length f R+(runBudget G.g w.length f R+setupBudget G.g w.length f)+1 := by
  unfold query
  by_cases hw : w=1
  · rw [dif_pos hw]
    change 1≤_
    omega
  · rw [dif_neg hw]
    let rs := (materialize G w roster).value
    let U := chartFuel (Fintype.card N) w.length f
    let V := chartFuel G.g w.length f
    let Q := rosterChoices w.length f R
    let E := entryBudget f w.length
    have hRs : rs.toFinset=table G w := materialize_exact G w roster hr
    have hRn : rs.Nodup := materialize_nodup G w roster
    have hU : ∀ r∈rs,r.head∈chartSpace G w := fun _ _ => Finset.mem_univ _
    have hRL : ∀ r∈rs,r.inputs.length≤R := fun r h => emitted_rank G w
      (hRs ▸ List.mem_toFinset.mpr h) hR
    have hF := fuel_covers G w f hf
    have hUV : U≤V := Nat.mul_le_mul_right _ G.card_le
    have hFV := hF.trans hUV
    have hRsLen : rs.length≤G.g*Q := by
      rw [←List.toFinset_card_of_nodup hRn,hRs]
      have h := table_count G w f R hf hR
      simpa only [Q,rosterChoices,pieceBudget,←pow_mul,Nat.mul_assoc] using h
    let ch := Weighted.run (eqEntry G w) rs U
    have hCh : ch.steps≤(Metered.runList rs U).steps*(E+1) :=
      Weighted.run_scale _ (eqEntry_exact G w) rs U E (fun x y => eqEntry_steps G w x y f hf)
    have hBase := Metered.runList_charge (chartSpace G w) rs R hU hRL U
    have hB : (Metered.runList rs U).steps≤1+V*(2+G.g*Q*((R+1)*(V+2)+3)) := by
      apply hBase.trans
      have hp : (R+1)*((chartSpace G w).card+2)+3≤(R+1)*(V+2)+3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hFV 2)) 3
      exact Nat.add_le_add_left (Nat.mul_le_mul hUV
        (Nat.add_le_add_left (Nat.mul_le_mul hRsLen hp) 2)) 1
    have hN : ch.value.Nodup := by
      change (Weighted.run (eqEntry G w) rs U).value.Nodup
      rw [Weighted.run_value _ (eqEntry_exact G w)]
      exact Metered.runList_nodup rs U
    have hD : ch.value.length≤V := by
      rw [←List.toFinset_card_of_nodup hN]
      apply le_trans _ hFV
      apply Finset.card_le_card
      change (Weighted.run (eqEntry G w) rs U).value.toFinset⊆chartSpace G w
      rw [Weighted.run_value _ (eqEntry_exact G w),Metered.runList_eq]
      exact run_subset _ _ (fun r hr => hU r (List.mem_toFinset.mp hr)) U
    have hScan := Weighted.scan_scale (eqEntry G w) ch.value (rootEntry G w hw) E
      (fun x y => eqEntry_steps G w x y f hf)
    rw [Metered.scan_charge] at hScan
    have hS := hScan.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hD 1))
    have hAsm := materialize_meter G w roster hn hr f R hf hR
    change (materialize G w roster).steps+(ch.steps+(Weighted.scan (eqEntry G w) ch.value
      (rootEntry G w hw)).steps+1+setupBudget (Fintype.card N) w.length f)+1≤_
    apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add hAsm
    apply Nat.add_le_add _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right G.card_le _) _) _)
    unfold runBudget
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (hCh.trans (Nat.mul_le_mul_right _ hB)) hS) 1

def queryWithEmpty (roster : List (P13.MCFG.FanOne.RuleId G.grammar)) (f : ℕ)
    (e : Bool) : Work Bool :=
  if w=1 then ⟨e,1⟩ else ⟨(query G w roster f).value,(query G w roster f).steps+1⟩

theorem queryWithEmpty_correct (roster : List (P13.MCFG.FanOne.RuleId G.grammar))
    (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) (f : ℕ) (hf : ∀ X,G.grammar.fan X≤f)
    (e : Bool) : (queryWithEmpty G w roster f e).value=true ↔
      w∈G.lang ∨ (w=1 ∧ e=true) := by
  by_cases h : w=1
  · have hneg : w∉G.lang := fun hmem =>
      (show (query G w roster f).value≠true by simp [query,h]) ((query_correct G w roster hr f hf).mpr hmem)
    have hn : (1 : Word A)∉G.lang := h ▸ hneg
    simp [queryWithEmpty,h,hn]
  · simpa [queryWithEmpty,h] using query_correct G w roster hr f hf

theorem queryWithEmpty_meter (roster : List (P13.MCFG.FanOne.RuleId G.grammar))
    (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) (f R : ℕ)
    (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) (e : Bool) :
    (queryWithEmpty G w roster f e).steps≤
      materializeBudget G.g w.length f R+(runBudget G.g w.length f R+setupBudget G.g w.length f)+2 := by
  unfold queryWithEmpty
  by_cases h : w=1
  · rw [if_pos h]
    change 1≤_
    omega
  · rw [if_neg h]
    exact Nat.add_le_add_right (query_meter G w roster hn hr f R hf hR) 1

end P13.MCFG.QueryChart
