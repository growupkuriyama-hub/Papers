import P13.OneSidedComputedThickness
import P13.MeteredQueryAssembly
import Mathlib.Data.List.Nodup

/-! Meter the original-rule thickness computation from an explicit
numbered roster. The mark uses an integer rule position, not a
unit-cost comparison of arbitrary rule templates. -/
namespace P13.MCFG.MarkedThickness.Metered

open P11.FixedTyping P11.WordWork P13.Lower P13.MCFG.FanOne
open P13.MCFG.QueryChart
variable {A N : Type*} {n : ℕ} (G : CountedMCFG A N) (e : (N×Bool) ≃ Fin n)

def choices (marked : Bool) (rank : ℕ) : List (Choice rank) :=
  none::((List.finRange rank).map (fun j => some (some j))++
    if marked then [some none] else [])

theorem choices_length (marked : Bool) (rank : ℕ) : (choices marked rank).length≤rank+2 := by
  cases marked <;> simp [choices]

theorem choices_exact (r q : RuleId G.grammar) (marked : Bool) (h : marked=true ↔ r=q)
    (m : Choice r.2.rank) : m∈choices marked r.2.rank ↔ Permitted G q r m := by
  rcases m with _|(_|i)
  · simp [choices,Permitted]
  · cases hm : marked <;> simp_all [choices,Permitted]
  · simp [choices,Permitted]

variable (roster : List (RuleId G.grammar))

def chooseRow (q j : Fin roster.length) : Work (List (WeightedDerivation.Rule (Fin n))) :=
  let r := roster.get j
  let ms := choices (decide (q=j)) r.2.rank
  let bs := List.ofFn r.2.template.body
  let a := bs.flatten.length
  ⟨ms.map (record G e r),j.val+3+(r.2.rank+2)*(r.2.rank+bs.length+3*a+5)⟩

def records (q : Fin roster.length) : Work (List (WeightedDerivation.Rule (Fin n))) :=
  (P11.WordWork.flatMap (chooseRow G e roster q) (List.finRange roster.length))

variable [DecidableEq (RuleId G.grammar)]

theorem records_exact (q : Fin roster.length)
    (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) :
    (records G e roster q).value.toFinset=table G e (roster.get q) := by
  ext x
  rw [List.mem_toFinset,records,flatMap_value,List.mem_flatMap,emitted_exact]
  simp only [chooseRow,List.mem_map,List.mem_finRange,true_and]
  have hc (j : Fin roster.length) :
      decide (q=j)=true ↔ roster.get j=roster.get q := by
    rw [decide_eq_true_eq]
    exact ⟨fun h => congrArg roster.get h.symm,fun h => ((List.nodup_iff_injective_get.mp hn) h).symm⟩
  constructor
  · rintro ⟨j,m,hm,rfl⟩
    exact ⟨roster.get j,(hr _).mp (List.get_mem _ _),m,
      (choices_exact G _ _ _ (hc j) _).mp hm,rfl⟩
  · rintro ⟨r,hr',m,hm,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((hr r).mpr hr')
    subst r
    exact ⟨j,m,(choices_exact G _ _ _ (hc j) _).mpr hm,rfl⟩

def rowsDebit (g f R : ℕ) := 1+g*(g+4+(R+2)*(R+f+3*g+6))

omit [DecidableEq (RuleId G.grammar)] in
theorem records_bounds [Fintype N] (q : Fin roster.length)
    (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable)
    (f R : ℕ) (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (records G e roster q).steps≤rowsDebit G.g f R ∧
      (records G e roster q).value.length≤G.g*(R+2) := by
  have hLen : roster.length≤G.g := by
    classical
    rw [←List.toFinset_card_of_nodup hn,show roster.toFinset=G.ruleTable from Finset.ext (by simp [hr])]
    exact original_rules_le G
  have hOne (j : Fin roster.length) :
      (chooseRow G e roster q j).steps ≤ G.g+3+(R+2)*(R+f+3*G.g+5) ∧
        (chooseRow G e roster q j).value.length≤R+2 := by
    let r := roster.get j
    have hm := (hr r).mp (List.get_mem roster j)
    have hL := rule_literal_len G r hm
    have ht := hR r.1 r.2 ((G.exactRules r).mp hm)
    have hq := j.isLt.le.trans hLen
    have hd := hf r.1
    refine ⟨?_,?_⟩
    · unfold chooseRow
      dsimp only
      rw [List.length_ofFn]
      apply Nat.add_le_add (Nat.add_le_add_right hq 3)
      exact Nat.mul_le_mul (Nat.add_le_add_right ht 2)
        (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ht hd) (Nat.mul_le_mul_left _ hL)) _)
    · exact (List.length_map ..).trans_le ((choices_length _ _).trans (Nat.add_le_add_right ht 2))
  obtain ⟨hs,hl⟩ := flatMap_bounds (chooseRow G e roster q) (List.finRange roster.length) _ _
    (fun j _ => hOne j)
  rw [List.length_finRange] at hs hl
  refine ⟨?_,hl.trans (Nat.mul_le_mul_right _ hLen)⟩
  unfold rowsDebit
  change (records G e roster q).steps≤_ at hs
  have hK : G.g+3+(R+2)*(R+f+3*G.g+5)+(R+2)+1=G.g+4+(R+2)*(R+f+3*G.g+6) := by ring
  rw [hK] at hs
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) 1)

def measuredLeast (q : Fin roster.length) : Work (WithTop ℕ) :=
  (records G e roster q).thenDo fun t =>
    let z := WeightedDerivation.Meter.run t n
    ⟨z.value.get (e (G.start,true)),z.steps+2⟩

theorem least_exact (q : Fin roster.length)
    (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) :
    (measuredLeast G e roster q).value=leastUse G e (roster.get q) := by
  unfold measuredLeast leastUse Work.thenDo
  simp only [WeightedDerivation.Meter.run_exact,records_exact G e roster q hn hr]

def leastBudget (g f R : ℕ) :=
  rowsDebit g f R+(2*g+1+(2*g)*(1+(2*g)*(1+g*(R+2)*(2*R+4))))+3

theorem least_steps [Fintype N] (q : Fin roster.length)
    (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable)
    (f R : ℕ) (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (measuredLeast G e roster q).steps≤leastBudget G.g f R := by
  obtain ⟨hs,hl⟩ := records_bounds G e roster q hn hr f R hf hR
  let rs := (records G e roster q).value
  have hk (r : WeightedDerivation.Rule (Fin n)) (hm : r∈rs) : r.child.length≤R := by
    have hTable := records_exact G e roster q hn hr
    have hm' : r∈table G e (roster.get q) := hTable ▸ List.mem_toFinset.mpr hm
    obtain ⟨p,hp,m,_,rfl⟩ := (emitted_exact G e _).mp hm'
    rw [child_len]
    exact hR p.1 p.2 ((G.exactRules p).mp hp)
  have h := WeightedDerivation.Meter.run_charge rs n R hk
  have hN := round_count G e
  have hUp := h.trans (Nat.add_le_add (Nat.add_le_add_right hN 1)
    (Nat.mul_le_mul hN (Nat.add_le_add_left (Nat.mul_le_mul hN
      (Nat.add_le_add_left (Nat.mul_le_mul_right (2*R+4) hl) 1)) 1)))
  exact Nat.add_le_add_right (Nat.add_le_add hs (Nat.add_le_add_right hUp 2)) 1

def mergeMax : List (WithTop ℕ)→Work (WithTop ℕ)
  | [] => ⟨⊥,1⟩
  | x::xs =>
    let t := mergeMax xs
    ⟨max x t.value,t.steps+1⟩

theorem mergeMax_charge (xs : List (WithTop ℕ)) :
    (mergeMax xs).steps=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mergeMax,ih]

theorem mergeMax_le (xs : List (WithTop ℕ)) (v : WithTop ℕ) :
    (mergeMax xs).value≤v ↔ ∀ x∈xs,x≤v := by
  induction xs with
  | nil => simp [mergeMax]
  | cons x xs ih => simp [mergeMax,max_le_iff,ih]

def measuredThickness : Work (WithTop ℕ) :=
  (P11.WordWork.map (measuredLeast G e roster) (List.finRange roster.length)).thenDo mergeMax

theorem thickness_exact (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) :
    (measuredThickness G e roster).value=thickness G e := by
  apply le_antisymm
  · unfold measuredThickness Work.thenDo thickness
    rw [mergeMax_le,map_value]
    rintro v hv
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
    rw [least_exact G e roster q hn hr]
    exact Finset.le_sup (f:=fun p : RuleId G.grammar => leastUse G e p) ((hr _).mp (List.get_mem _ _))
  · unfold measuredThickness Work.thenDo thickness
    rw [Finset.sup_le_iff]
    intro r hm
    obtain ⟨q,hq⟩ := List.mem_iff_get.mp ((hr r).mpr hm)
    rw [←hq,←least_exact G e roster q hn hr]
    rw [map_value]
    have hv : (measuredLeast G e roster q).value∈
        (List.finRange roster.length).map (fun q => (measuredLeast G e roster q).value) :=
      List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩
    exact (mergeMax_le _ _).mp le_rfl _ hv

def thicknessBudget (g f R : ℕ) := 3+g*(leastBudget g f R+2)

theorem thickness_steps [Fintype N] (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable)
    (f R : ℕ) (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (measuredThickness G e roster).steps≤thicknessBudget G.g f R := by
  have hLen : roster.length≤G.g := by
    rw [←List.toFinset_card_of_nodup hn,show roster.toFinset=G.ruleTable from Finset.ext (by simp [hr])]
    exact original_rules_le G
  have hs := map_steps (measuredLeast G e roster) (List.finRange roster.length) (leastBudget G.g f R)
    (fun q _ => least_steps G e roster q hn hr f R hf hR)
  rw [List.length_finRange] at hs
  unfold measuredThickness Work.thenDo thicknessBudget
  dsimp only
  rw [mergeMax_charge,map_value,List.length_map,List.length_finRange]
  have hS := Nat.mul_le_mul_right (leastBudget G.g f R+2) hLen
  have he : roster.length*(leastBudget G.g f R+2)=roster.length*(leastBudget G.g f R+1)+roster.length := by ring
  omega

end P13.MCFG.MarkedThickness.Metered
