import P13.Stage5BatchThickness
import P13.CountedMCFGSize

/-! List presentation of the two Stage-5 charts. Cache every rule
excess once and share it across its dependency arcs and the final
marked-rule maximum. The work debit counts chart/register operations,
not bit operations or time measured on the host. -/
namespace P13.MCFG.Stage5
open P11.WordWork P13.Lower P13.MCFG.FanOne
open P13.WeightedDerivation (liftCost)
open scoped BigOperators

variable {A N : Type*} {n : ℕ} (C : CountedMCFG A N) (names : N≃Fin n)

/-- The executable chart receives the supplied list of native rules.
No arbitrary enumeration of a Finset is computed. -/
structure BatchRoster where
  entries : List (RuleId C.grammar)
  nodup : entries.Nodup
  exact : ∀ r, r∈entries ↔ r∈C.ruleTable

variable (R : BatchRoster C)

abbrev ExcessRow := RuleId C.grammar×ℕ

def excessRows (mu : Vector (WithTop ℕ) n) : List (ExcessRow C) :=
  R.entries.map (fun r => (r,computedDebit C names mu r))

def cachedArcs (row : ExcessRow C) : List (WeightedDerivation.Rule (Fin n)) :=
  List.ofFn fun j : Fin row.1.2.rank =>
    ⟨names (row.1.2.child j),[names row.1.1],row.2⟩

def cachedDependencyList (rows : List (ExcessRow C)) : List (WeightedDerivation.Rule (Fin n)) :=
  dependencySeed names C.start :: rows.flatMap (cachedArcs C names)

theorem excess_row_mem (mu : Vector (WithTop ℕ) n) (v : ExcessRow C) :
    v∈excessRows C names R mu ↔ v.1∈C.ruleTable ∧ v.2=computedDebit C names mu v.1 := by
  rw [excessRows,List.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨(R.exact _).mp hr,rfl⟩
  · rintro ⟨hr,he⟩
    exact ⟨v.1,(R.exact _).mpr hr,Prod.ext rfl he.symm⟩

theorem cached_dependencies_exact (mu : Vector (WithTop ℕ) n) :
    (cachedDependencyList C names (excessRows C names R mu)).toFinset=
      dependencyTable C names mu := by
  ext d
  rw [List.mem_toFinset,dependencyTable_exact]
  simp only [cachedDependencyList,List.mem_cons,List.mem_flatMap,cachedArcs,List.mem_ofFn]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨⟨r,w⟩,hr,j,hj⟩
    obtain ⟨hR,hW⟩ := (excess_row_mem C names R mu _).mp hr
    change w=computedDebit C names mu r at hW
    subst w
    exact ⟨r,hR,j,hj⟩
  · rintro ⟨r,hr,j,hj⟩
    exact ⟨(r,computedDebit C names mu r),(excess_row_mem C names R mu _).mpr ⟨hr,rfl⟩,j,hj⟩

def plainRows : List (WeightedDerivation.Rule (Fin n)) :=
  R.entries.map (plainRecord C names)

theorem plain_rows_exact : (plainRows C names R).toFinset=plainRules C names := by
  ext r
  simp [plainRows,plainRules,Finset.mem_image,R.exact]

def cachedCost (mu dist : Vector (WithTop ℕ) n) (row : ExcessRow C) : WithTop ℕ :=
  mu.get (names C.start)+dist.get (names row.1.1)+liftCost row.2

def cachedMaximum (mu dist : Vector (WithTop ℕ) n) (rows : List (ExcessRow C)) : WithTop ℕ :=
  rows.foldr (fun r z => max (cachedCost C names mu dist r) z) ⊥

theorem cached_maximum_le (mu dist : Vector (WithTop ℕ) n) (rows : List (ExcessRow C)) (T : WithTop ℕ) :
    cachedMaximum C names mu dist rows≤T ↔ ∀ r∈rows,cachedCost C names mu dist r≤T := by
  induction rows with
  | nil => simp [cachedMaximum]
  | cons r rows ih =>
    simp only [cachedMaximum,List.foldr_cons,max_le_iff] at *
    rw [ih]
    constructor
    · rintro ⟨hr,ht⟩ z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hr
      · exact ht z hz
    · intro h
      exact ⟨h _ List.mem_cons_self,fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

theorem cached_maximum_exact (mu dist : Vector (WithTop ℕ) n) :
    cachedMaximum C names mu dist (excessRows C names R mu) =
      C.ruleTable.sup (batchCost C names (mu,dist)) := by
  apply le_antisymm
  · apply (cached_maximum_le C names mu dist _ _).mpr
    intro r hr
    obtain ⟨hR,hW⟩ := (excess_row_mem C names R mu r).mp hr
    unfold cachedCost
    rw [hW]
    exact Finset.le_sup (f:=batchCost C names (mu,dist)) hR
  · rw [Finset.sup_le_iff]
    intro r hr
    exact (cached_maximum_le C names mu dist _ _).mp le_rfl
      (r,computedDebit C names mu r) ((excess_row_mem C names R mu _).mpr ⟨hr,rfl⟩)

/-- Charge original-rule visits, symbols/child slots traversed,
forming unary records and reducing the final vector lookups.
The two chart runs retain their separately audited debits. -/
def batchPreparationDebit : ℕ :=
  8+(R.entries.map (fun r => 20*ruleCost r)).sum

def meteredBatchThickness : Work (WithTop ℕ) :=
  let mu := WeightedDerivation.Meter.run (plainRows C names R) n
  let cached := excessRows C names R mu.value
  let dist := WeightedDerivation.Meter.run (cachedDependencyList C names cached) n
  ⟨cachedMaximum C names mu.value dist.value cached,
    mu.steps+dist.steps+batchPreparationDebit C R⟩

theorem metered_batch_exact :
    (meteredBatchThickness C names R).value=batchThickness C names := by
  have hM : (WeightedDerivation.Meter.run (plainRows C names R) n).value=unmarkedMinima C names := by
    rw [WeightedDerivation.Meter.run_exact,plain_rows_exact,unmarkedMinima]
  simp only [meteredBatchThickness,hM,WeightedDerivation.Meter.run_exact,cached_dependencies_exact,
    cached_maximum_exact,batchThickness,batchCharts]

section Bounds

variable [Fintype N]

theorem sum_ruleCost_le : (∑ r∈C.ruleTable,ruleCost r)≤C.g :=
  (Nat.le_add_left ..).trans (le_max_right ..)

theorem rule_count_le : C.ruleTable.card≤C.g := by
  have h : C.ruleTable.card≤∑ r∈C.ruleTable,ruleCost r := by
    calc
      _ = ∑ _ ∈ C.ruleTable,1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ _ => by unfold ruleCost; omega
  exact h.trans (sum_ruleCost_le C)

theorem shape_count_le (r : RuleId C.grammar) (hr : r∈C.ruleTable) : ruleCost r≤C.g :=
  (Finset.single_le_sum (f:=fun q : RuleId C.grammar => ruleCost q)
    (fun _ _ => Nat.zero_le _) hr).trans (sum_ruleCost_le C)

theorem plain_limits (r : WeightedDerivation.Rule (Fin n)) (hr : r∈plainRules C names) :
    r.literalCost≤C.g ∧ r.child.length≤C.g := by
  obtain ⟨p,hP,rfl⟩ := Finset.mem_image.mp hr
  refine ⟨?_,?_⟩
  · have h : (plainRecord C names p).literalCost≤ruleCost p := by
      unfold plainRecord ruleCost
      dsimp only
      omega
    exact h.trans (shape_count_le C p hP)
  · rw [plain_child_len]
    exact C.rank_le p.1 p.2 ((C.exactRules _).mp hP)

omit [Fintype N] in
theorem roster_sum (f : RuleId C.grammar→ℕ) :
    (R.entries.map f).sum=∑ r∈C.ruleTable,f r := by
  classical
  have he : R.entries.toFinset=C.ruleTable := by
    ext r; simpa only [List.mem_toFinset] using R.exact r
  have helper (xs : List (RuleId C.grammar)) (hN : xs.Nodup) :
      (xs.map f).sum=∑ x∈xs.toFinset,f x := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨hn,hrest⟩ := List.nodup_cons.mp hN
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hn),ih hrest]
  rw [←he]
  exact helper R.entries R.nodup

theorem cached_dependency_length_le (mu : Vector (WithTop ℕ) n) :
    (cachedDependencyList C names (excessRows C names R mu)).length≤C.g+1 := by
  rw [cachedDependencyList,List.length_cons,List.length_flatMap]
  simp only [cachedArcs,List.length_ofFn,excessRows,List.map_map,Function.comp_def]
  rw [roster_sum C R]
  apply Nat.add_le_add_right _ 1
  exact (Finset.sum_le_sum (fun r _ => show r.2.rank≤ruleCost r by unfold ruleCost; omega)).trans
    (sum_ruleCost_le C)

omit [Fintype N] in
theorem dependency_arity (mu : Vector (WithTop ℕ) n) (r : WeightedDerivation.Rule (Fin n))
    (hr : r∈dependencyTable C names mu) : r.child.length≤1 := by
  rcases (dependencyTable_exact C names mu _).mp hr with rfl|⟨q,_,j,rfl⟩
  · exact Nat.zero_le _
  · exact le_rfl

include names in
theorem number_names_le : n≤C.g := by
  have he : n=Fintype.card N := (Fintype.card_fin n).symm.trans (Fintype.card_congr names).symm
  rw [he]
  exact C.card_le

theorem metered_batch_charge :
    let g := C.g
    (meteredBatchThickness C names R).steps≤
      (g+1+g*(1+g*(1+g*(2*g+4))))+
      (g+1+g*(1+g*(1+(g+1)*6)))+
      (8+20*g) := by
  let rs := plainRows C names R
  let rows := excessRows C names R (WeightedDerivation.Meter.run rs n).value
  let ds := cachedDependencyList C names rows
  have hn := number_names_le C names
  have hR : rs.length≤C.g := by
    change (plainRows C names R).length≤C.g
    simp only [plainRows,List.length_map]
    have he : (R.entries.map (fun _ => 1)).sum=∑ _ ∈ C.ruleTable,1 := roster_sum C R _
    simpa using (show R.entries.length≤C.g from by
      have hLen : R.entries.length=C.ruleTable.card := by simpa using he
      exact hLen.trans_le (rule_count_le C))
  have hD : ds.length≤C.g+1 := cached_dependency_length_le C names R _
  have hA := WeightedDerivation.Meter.run_charge rs n C.g (fun r hr =>
    (plain_limits C names r (by rw [←plain_rows_exact]; exact List.mem_toFinset.mpr hr)).2)
  have hB := WeightedDerivation.Meter.run_charge ds n 1 (fun r hr =>
    dependency_arity C names _ r (by rw [←cached_dependencies_exact]; exact List.mem_toFinset.mpr hr))
  have hPrep : batchPreparationDebit C R≤8+20*C.g := by
    unfold batchPreparationDebit
    rw [roster_sum C R,←Finset.mul_sum]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_ruleCost_le C)) _
  have f {a b : ℕ} (ht : a≤C.g) (hc : b≤C.g) : 1+a*(1+b*(2*C.g+4))≤
      1+C.g*(1+C.g*(2*C.g+4)) :=
    Nat.add_le_add_left (Nat.mul_le_mul ht (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)) _
  have g {a b : ℕ} (ht : a≤C.g) (hc : b≤C.g+1) : 1+a*(1+b*6)≤1+C.g*(1+(C.g+1)*6) :=
    Nat.add_le_add_left (Nat.mul_le_mul ht (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)) _
  change (WeightedDerivation.Meter.run rs n).steps+(WeightedDerivation.Meter.run ds n).steps+
    batchPreparationDebit C R≤_
  exact Nat.add_le_add (Nat.add_le_add
    (hA.trans (Nat.add_le_add (Nat.succ_le_succ hn) (Nat.mul_le_mul hn (f hn hR))))
    (hB.trans (Nat.add_le_add (Nat.succ_le_succ hn) (Nat.mul_le_mul hn (g hn hD))))) hPrep

end Bounds

end P13.MCFG.Stage5

namespace P13.Comparison
open P11.FixedTyping P13.Lower P13.MCFG.Stage5 P13.TupleContext P13.Collect
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} [DecidableEq A]

/-- The same one-sided inclusion decision now uses the explicit
roster and the metered shared-excess calculation. -/
def stage5SharedInclusion {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {n : ℕ}
    (G : CountedMCFG A N) (H : CountedMCFG A M) (names : N≃Fin n) (R : BatchRoster G)
    (e e' : Bool) (bs : List (Word A)) (Reg : RegularExpression A) (c D g : ℕ) : Option Bool :=
  WithTop.recTopCoe none
    (fun T => some (inclusionCheck G H e e' bs Reg (comparisonBound c D g (max 1 T))))
    (meteredBatchThickness G names R).value

theorem stage5_shared_inclusion_eq {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {n : ℕ} (G : CountedMCFG A N) (H : CountedMCFG A M) (names : N≃Fin n) (R : BatchRoster G)
    (e e' : Bool) (bs : List (Word A)) (Reg : RegularExpression A) (c D g : ℕ) :
    stage5SharedInclusion G H names R e e' bs Reg c D g=stage5Inclusion G H names e e' bs Reg c D g := by
  unfold stage5SharedInclusion stage5Inclusion
  rw [metered_batch_exact]

end P13.Comparison
