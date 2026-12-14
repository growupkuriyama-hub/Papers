import P13.Stage5DependencyChart
import P13.OneSidedComputedThickness

/-! One unmarked chart, one source-distance chart, then a cheap
lookup for each original marked rule. No separate marked chart
or terminal-word enumeration occurs in this algorithm. -/
namespace P13.MCFG.Stage5
open P13.Lower P13.MCFG.FanOne
open P13.WeightedDerivation (liftCost)

variable {A N : Type*} {n : ℕ} (C : CountedMCFG A N) (names : N≃Fin n)

def batchCharts : Vector (WithTop ℕ) n×Vector (WithTop ℕ) n :=
  let row := unmarkedMinima C names
  let paths := WeightedDerivation.solve (dependencyTable C names row) n
  (row,paths)

def batchCost (tables : Vector (WithTop ℕ) n×Vector (WithTop ℕ) n)
    (r : RuleId C.grammar) : WithTop ℕ :=
  tables.1.get (names C.start) + tables.2.get (names r.1) + liftCost (computedDebit C names tables.1 r)

def batchThickness : WithTop ℕ :=
  let charts := batchCharts C names
  C.ruleTable.sup (batchCost C names charts)

theorem batchCost_iff (P : ShortPlan C.grammar) (r : RuleId C.grammar) (hr : r∈C.ruleTable) (T : ℕ) :
    batchCost C names (batchCharts C names) r≤liftCost T ↔
      ∃ t : Tree C.grammar C.start, Uses r.2 t ∧ t.weight≤T := by
  change (unmarkedMinima C names).get (names C.start)+(dependencyDistances C names).get (names r.1)+
    liftCost (computedDebit C names (unmarkedMinima C names) r)≤liftCost T ↔ _
  rw [unmarked_minima_exact C names P,computed_debit_eq C names P,
    marked_minimum_iff_path P r.2 ((C.exactRules _).mp hr)]
  generalize he : (dependencyDistances C names).get (names r.1)=d
  constructor
  · intro h
    cases d with
    | top => simp [liftCost] at h
    | coe k =>
      have hk : (dependencyDistances C names).get (names r.1)≤liftCost k := he.trans_le le_rfl
      obtain ⟨p,hP⟩ := (dependency_distances_iff C names P r.1 k).mp hk
      have ha : liftCost (P.τ C.start+k+P.debit r.2)=
          liftCost (P.τ C.start)+(↑k : WithTop ℕ)+liftCost (P.debit r.2) := by
        unfold liftCost
        rw [map_add,map_add]
        rfl
      have hK : P.τ C.start+k+P.debit r.2≤T := by
        apply WithTop.coe_le_coe.mp
        change liftCost _≤liftCost _
        rw [ha]
        exact h
      exact ⟨p,by omega⟩
  · rintro ⟨p,hP⟩
    have hD := (dependency_distances_iff C names P r.1 (p.cost P)).mpr ⟨p,le_rfl⟩
    rw [he] at hD
    exact (add_le_add_right (add_le_add_left hD _) _).trans
      (by simpa [liftCost,←WithTop.coe_add] using (WithTop.coe_le_coe.mpr hP :
        (↑(P.τ C.start+p.cost P+P.debit r.2) : WithTop ℕ)≤↑T))

theorem batch_thickness_iff (P : ShortPlan C.grammar) (T : ℕ) :
    batchThickness C names≤liftCost T ↔ ThicknessLE C.grammar C.start T := by
  rw [batchThickness,Finset.sup_le_iff]
  constructor
  · intro h X r hr
    have hq := (C.exactRules ⟨X,r⟩).mpr hr
    exact (batchCost_iff C names P ⟨X,r⟩ hq T).mp (h _ hq)
  · intro h q hq
    exact (batchCost_iff C names P q hq T).mpr (h q.1 q.2 ((C.exactRules q).mp hq))

theorem withTop_eq_of_cut_eq {a b : WithTop ℕ}
    (h : ∀ T, a≤liftCost T ↔ b≤liftCost T) : a=b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe t =>
      have hFalse := (h t).mpr (show (↑t : WithTop ℕ)≤liftCost t from le_rfl)
      simp [liftCost] at hFalse
  | coe t =>
    cases b with
    | top =>
      have hFalse := (h t).mp (show (↑t : WithTop ℕ)≤liftCost t from le_rfl)
      simp [liftCost] at hFalse
    | coe u =>
      exact le_antisymm ((h u).mpr le_rfl) ((h t).mp le_rfl)

theorem batch_thickness_eq_marked {k : ℕ} (P : ShortPlan C.grammar)
    (markedNames : (N×Bool)≃Fin k) [DecidableEq (RuleId C.grammar)] :
    batchThickness C names=MarkedThickness.thickness C markedNames := by
  apply withTop_eq_of_cut_eq
  intro T
  exact (batch_thickness_iff C names P T).trans (MarkedThickness.thickness_iff C markedNames T).symm

end P13.MCFG.Stage5

namespace P13.Comparison
open P11.FixedTyping P13.Lower P13.TupleContext P13.Completion P13.Collect
open P13.MCFG P13.MCFG.FanOne P13.MCFG.Stage5 P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} [DecidableEq A]

def stage5Inclusion {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {n : ℕ}
    (G : CountedMCFG A N) (H : CountedMCFG A M) (names : N≃Fin n) (e e' : Bool)
    (bs : List (Word A)) (Reg : RegularExpression A) (c D g : ℕ) : Option Bool :=
  WithTop.recTopCoe none
    (fun T => some (inclusionCheck G H e e' bs Reg (comparisonBound c D g (max 1 T))))
    (batchThickness G names)

theorem stage5_inclusion_agrees {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {n k : ℕ} (G : CountedMCFG A N) (H : CountedMCFG A M) (names : N≃Fin n)
    (markedNames : (N×Bool)≃Fin k) [DecidableEq (RuleId G.grammar)] (P : ShortPlan G.grammar)
    (e e' : Bool) (bs : List (Word A)) (Reg : RegularExpression A) (c D g : ℕ) :
    stage5Inclusion G H names e e' bs Reg c D g=
      computedInclusion G H markedNames e e' bs Reg c D g := by
  unfold stage5Inclusion computedInclusion
  rw [batch_thickness_eq_marked G names P markedNames]


theorem stage5_inclusion_correct {S : Type*} [Fintype A] [Semigroup S] [Fintype S] [DecidableEq S]
    (s : PosWord A →ₙ* S) {f h : ℕ} (hf : 0<f) (hfh : f≤h)
    (hTwo : 2≤h) (onto : Function.Surjective s) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)) (c D : ℕ),
      ∀ {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {n : ℕ}
        (G : CountedMCFG A N) (H : CountedMCFG A M) (names : N≃Fin n)
        [DecidableEq (RuleId G.grammar)] (e e' : Bool) (B : ℕ),
        Admitted s G B f h → SubUpTo s (withEmpty H.lang e') h →
        (stage5Inclusion G H names e e' bs Reg c D G.g = some true ↔
          withEmpty G.lang e ⊆ withEmpty H.lang e') := by
  classical
  obtain ⟨Reg,bs,c,D,hOld⟩ := computed_inclusion_correct s hf hfh hTwo onto
  refine ⟨Reg,bs,c,D,?_⟩
  intro N M _ _ _ _ n G H names _ e e' B hA hH
  have hR : MCFG.PrintedTrimGap.RuleTrim G.grammar G.start := by
    intro X r hr
    obtain ⟨t,ht,_⟩ := hA.2.2.2.2.1 X r hr
    exact ⟨t,ht⟩
  have hLabel := (Geometry.label_trim_iff_has_all_heads G hR).mpr hA.2.2.1
  obtain ⟨P⟩ := MCFG.PrintedTrimGap.label_trim_short_plan hLabel
  let nam' := Fintype.equivFin (N×Bool)
  rw [stage5_inclusion_agrees G H names nam' P]
  exact hOld G H nam' e e' B hA hH

end P13.Comparison
