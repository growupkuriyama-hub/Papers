import P13.WeightedNoRepeatedLabel
import P13.IndependentGoodMCFGLowerBound
import Mathlib.Data.Fintype.Option

/-! A weighted image of a native grammar with one designated rule.
A true bit means a chosen occurrence in the subtree. To avoid
exponential assignments, it is enough to propagate a single
occurrence (at this node or through a single child). -/
namespace P13.MCFG.MarkedThickness

open P13.Lower P13.MCFG.FanOne
open scoped BigOperators

abbrev Choice (k : ℕ) := Option (Option (Fin k))

def parent {k : ℕ} (m : Choice k) : Bool := m.isSome

def mark {k : ℕ} (m : Choice k) (i : Fin k) : Bool :=
  match m with
  | some (some j) => decide (i=j)
  | _ => false

variable {A N : Type*} {n : ℕ} (G : CountedMCFG A N) (e : (N×Bool) ≃ Fin n)
variable (q : RuleId G.grammar)

def Permitted (r : RuleId G.grammar) (m : Choice r.2.rank) : Prop :=
  m = some none → r=q

instance allowed [DecidableEq (RuleId G.grammar)] (r : RuleId G.grammar) (m : Choice r.2.rank) :
    Decidable (Permitted G q r m) := by
  unfold Permitted
  infer_instance

def record (r : RuleId G.grammar) (m : Choice r.2.rank) :
    WeightedDerivation.Rule (Fin n) :=
  ⟨e (r.1,parent m),List.ofFn (fun i => e (r.2.child i,mark m i)),
    letters (List.ofFn r.2.template.body).flatten⟩

theorem child_len (r : RuleId G.grammar) (m : Choice r.2.rank) :
    (record G e r m).child.length = r.2.rank := List.length_ofFn

theorem child_at (r : RuleId G.grammar) (m : Choice r.2.rank) (i : Fin r.2.rank) :
    (record G e r m).child.get (Fin.cast (child_len G e r m).symm i) =
      e (r.2.child i,mark m i) := by
  simp [record,List.get_eq_getElem]

variable [DecidableEq (RuleId G.grammar)]

def emitted (r : RuleId G.grammar) : Finset (WeightedDerivation.Rule (Fin n)) :=
  ((Finset.univ : Finset (Choice r.2.rank)).filter (Permitted G q r)).image (record G e r)

def table : Finset (WeightedDerivation.Rule (Fin n)) := G.ruleTable.biUnion (emitted G e q)

theorem emitted_exact {v : WeightedDerivation.Rule (Fin n)} :
    v∈table G e q ↔ ∃ r∈G.ruleTable, ∃ m : Choice r.2.rank, Permitted G q r m ∧ record G e r m=v := by
  simp [table,emitted,Finset.mem_image, and_assoc]

theorem tagged_count (r : RuleId G.grammar) : (emitted G e q r).card ≤ r.2.rank+2 := by
  unfold emitted
  calc
    _ ≤ ((Finset.univ : Finset (Choice r.2.rank)).filter (Permitted G q r)).card :=
      Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Choice r.2.rank)).card := Finset.card_filter_le ..
    _ = r.2.rank+2 := by simp [Choice,Fintype.card_option,Nat.add_assoc]

theorem table_count :
    (table G e q).card≤∑ r∈G.ruleTable, (r.2.rank+2) :=
  (Finset.card_biUnion_le).trans
    (Finset.sum_le_sum fun r _ => tagged_count G e q r)

abbrev WTree (z : Fin n) := WeightedDerivation.Tree (table G e q) z

def WTree.reindex {x y : Fin n} (h : x=y) (t : WTree G e q x) : WTree G e q y :=
  cast (congrArg (WTree G e q) h) t

theorem WTree.reindex_cost {x y : Fin n} (h : x=y) (t : WTree G e q x) :
    WeightedDerivation.Tree.cost _ (WTree.reindex G e q h t)=WeightedDerivation.Tree.cost _ t := by
  subst y
  rfl

def pack (r : RuleId G.grammar) (hr : r∈G.ruleTable) (m : Choice r.2.rank)
    (hm : Permitted G q r m)
    (kids : ∀ i : Fin r.2.rank,WTree G e q (e (r.2.child i,mark m i))) :
    WTree G e q (e (r.1,parent m)) :=
  .node (record G e r m) ((emitted_exact G e q).mpr ⟨r,hr,m,hm,rfl⟩)
    (fun j => WTree.reindex G e q
      (by
        have hh := (child_at G e r m (Fin.cast (child_len G e r m) j)).symm
        have hj : Fin.cast (child_len G e r m).symm (Fin.cast (child_len G e r m) j)=j := Fin.ext rfl
        rw [hj] at hh
        exact hh)
      (kids (Fin.cast (child_len G e r m) j)))

theorem pack_cost (r : RuleId G.grammar) (hr : r∈G.ruleTable) (m : Choice r.2.rank)
    (hm : Permitted G q r m)
    (kids : ∀ i : Fin r.2.rank,WTree G e q (e (r.2.child i,mark m i))) :
    WeightedDerivation.Tree.cost _ (pack G e q r hr m hm kids)=
      (record G e r m).literalCost + ∑ i, WeightedDerivation.Tree.cost _ (kids i) := by
  simp only [pack,WeightedDerivation.Tree.cost,WTree.reindex_cost]
  congr 1
  exact Fintype.sum_equiv (finCongr (child_len G e r m)) _ _ (fun _ => rfl)

end P13.MCFG.MarkedThickness
