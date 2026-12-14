import P13.Stage5RuleDistances
import P13.WeightedNoRepeatedLabel
import P13.WeightedCostBits
import P13.MeteredWeightTable

/-! The unmarked phase of the Stage-5 algorithm: one weighted
derivation chart on exactly |V| labels. No rule-use bit is included. -/
namespace P13.MCFG.Stage5
open P13.Lower P13.MCFG.FanOne
open scoped BigOperators

variable {A N : Type*} {n : ℕ} (C : CountedMCFG A N) (names : N≃Fin n)

def plainRecord (r : RuleId C.grammar) : WeightedDerivation.Rule (Fin n) :=
  ⟨names r.1,List.ofFn (fun j : Fin r.2.rank => names (r.2.child j)),
    letters (List.ofFn r.2.template.body).flatten⟩

def plainRules : Finset (WeightedDerivation.Rule (Fin n)) :=
  C.ruleTable.image (plainRecord C names)

theorem plain_child_len (r : RuleId C.grammar) :
    (plainRecord C names r).child.length=r.2.rank := List.length_ofFn

theorem plain_child_at (r : RuleId C.grammar) (j : Fin r.2.rank) :
    (plainRecord C names r).child.get (Fin.cast (plain_child_len C names r).symm j)=
      names (r.2.child j) := by
  simp [plainRecord,List.get_eq_getElem]

abbrev PlainTree (x : Fin n) := WeightedDerivation.Tree (plainRules C names) x

def plainReindex {x y : Fin n} (h : x=y) (t : PlainTree C names x) : PlainTree C names y :=
  cast (congrArg (PlainTree C names) h) t

theorem plain_reindex_cost {x y : Fin n} (h : x=y) (t : PlainTree C names x) :
    (plainReindex C names h t).cost _=t.cost _ := by subst y; rfl

def plainPack (r : RuleId C.grammar) (hr : r∈C.ruleTable)
    (kids : ∀ i : Fin r.2.rank,PlainTree C names (names (r.2.child i))) : PlainTree C names (names r.1) :=
  .node (plainRecord C names r) (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
    (fun j => plainReindex C names
      (by
        have h := (plain_child_at C names r (Fin.cast (plain_child_len C names r) j)).symm
        rw [show Fin.cast (plain_child_len C names r).symm
          (Fin.cast (plain_child_len C names r) j)=j from Fin.ext rfl] at h
        exact h)
      (kids (Fin.cast (plain_child_len C names r) j)))

theorem plain_pack_cost (r : RuleId C.grammar) (hr : r∈C.ruleTable)
    (kids : ∀ i : Fin r.2.rank,PlainTree C names (names (r.2.child i))) :
    (plainPack C names r hr kids).cost _=
      (plainRecord C names r).literalCost + ∑ i,(kids i).cost _ := by
  simp only [plainPack,WeightedDerivation.Tree.cost,plain_reindex_cost]
  congr 1
  exact Fintype.sum_equiv (finCongr (plain_child_len C names r)) _ _ (fun _ => rfl)

theorem plain_lift {X : N} (t : Tree C.grammar X) :
    ∃ p : PlainTree C names (names X),p.cost _=t.weight := by
  induction t with
  | @node X r hr kids ih =>
    choose ts hs using ih
    let q : RuleId C.grammar := ⟨X,r⟩
    refine ⟨plainPack C names q ((C.exactRules q).mpr hr) ts,?_⟩
    rw [plain_pack_cost,MarkedThickness.native_node_weight]
    simp only [hs,plainRecord,q]

theorem plain_restore {q : Fin n} (t : PlainTree C names q) :
    ∃ u : Tree C.grammar (names.symm q),u.weight=t.cost _ := by
  induction t with
  | node r hr kids ih =>
    obtain ⟨⟨X,r⟩,hR,rfl⟩ := Finset.mem_image.mp hr
    change ∃ u : Tree C.grammar (names.symm (names X)),
      u.weight=(WeightedDerivation.Tree.node (plainRecord C names ⟨X,r⟩) hr kids).cost _
    rw [names.symm_apply_apply]
    let E := finCongr (plain_child_len C names ⟨X,r⟩).symm
    have hk (i : Fin r.rank) :
        ∃ u : Tree C.grammar (r.child i),u.weight=(kids (E i)).cost _ := by
      have h := ih (E i)
      have he : names.symm ((plainRecord C names ⟨X,r⟩).child.get (E i))=r.child i := by
        rw [show E i=Fin.cast (plain_child_len C names ⟨X,r⟩).symm i from rfl,
          plain_child_at,names.symm_apply_apply]
      rw [he] at h
      exact h
    choose ts hs using hk
    let hLegal := (C.exactRules ⟨X,r⟩).mp hR
    refine ⟨.node r hLegal ts,?_⟩
    rw [MarkedThickness.native_node_weight,WeightedDerivation.Tree.cost]
    change _+∑ i,(ts i).weight=_+∑ i,(kids i).cost _
    congr 1
    exact Fintype.sum_equiv E _ _ hs

def unmarkedMinima : Vector (WithTop ℕ) n := WeightedDerivation.solve (plainRules C names) n

theorem unmarked_minima_iff (X : N) (T : ℕ) :
    (unmarkedMinima C names).get (names X)≤WeightedDerivation.liftCost T ↔
      ∃ t : Tree C.grammar X,t.weight≤T := by
  unfold unmarkedMinima
  rw [WeightedDerivation.solve_complete]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨t,ht⟩ := plain_restore C names p
    let lift {U V : N} (e : U=V) (u : Tree C.grammar U) : Tree C.grammar V := e ▸ u
    have good {U V : N} (e : U=V) (u : Tree C.grammar U) : (lift e u).weight=u.weight := by
      subst V; rfl
    let u := lift (names.symm_apply_apply X) t
    exact ⟨u,(good _ _).trans_le (ht.trans_le hp)⟩
  · rintro ⟨t,ht⟩
    obtain ⟨p,hp⟩ := plain_lift C names t
    exact ⟨p,hp.trans_le ht⟩

theorem unmarked_minima_exact (P : ShortPlan C.grammar) (X : N) :
    (unmarkedMinima C names).get (names X)=WeightedDerivation.liftCost (P.τ X) := by
  have hUpper := (unmarked_minima_iff C names X (P.τ X)).mpr ⟨P.tree X,le_rfl⟩
  cases h : (unmarkedMinima C names).get (names X) with
  | top =>
    have hBad : ¬(⊤ : WithTop ℕ)≤WeightedDerivation.liftCost (P.τ X) :=
      not_le_of_gt (WithTop.coe_lt_top _)
    exact (hBad (h ▸ hUpper)).elim
  | coe v =>
    have hv : (unmarkedMinima C names).get (names X)≤WeightedDerivation.liftCost v := h.trans_le le_rfl
    obtain ⟨t,ht⟩ := (unmarked_minima_iff C names X v).mp hv
    exact le_antisymm (h ▸ hUpper) (WithTop.coe_le_coe.mpr ((P.least X t).trans ht))

theorem plain_rules_count : (plainRules C names).card≤C.ruleTable.card := Finset.card_image_le

end P13.MCFG.Stage5
