import P13.MCFGSuccessfulRules

/-! The native successful-use trimming has an exact finite rule table,
and never increases size or the lengths of marked successful trees. -/
namespace P13.MCFG.Successful
open P11.FixedTyping P13.Lower P13.MCFG.FanOne

variable {A N : Type*} (G : CountedMCFG A N)

def LiveRuleId (r : RuleId G.grammar) : Prop := LiveRule G r.2

noncomputable def liveRuleTable : Finset (RuleId G.grammar) := by
  classical
  exact G.ruleTable.filter (LiveRuleId G)

noncomputable def keptRule (r : {r : RuleId G.grammar // r∈liveRuleTable G}) :
    RuleId (grammar G) := by
  classical
  have hLive : LiveRule G r.val.2 := (Finset.mem_filter.mp r.property).2
  exact ⟨⟨r.val.1,⟨r.val.2,hLive⟩⟩,shape G r.val.2 hLive⟩

noncomputable def trimTable : Finset (RuleId (grammar G)) := by
  classical
  exact (liveRuleTable G).attach.image (keptRule G)

theorem trimTable_exact (r : RuleId (grammar G)) :
    r∈trimTable G ↔ r.2∈(grammar G).rules r.1 := by
  classical
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    exact shape_legal G q.val.2 (Finset.mem_filter.mp q.property).2
  · rintro ⟨q,hq,hShape⟩
    let p : RuleId G.grammar := ⟨r.1.val,q⟩
    have hp : p∈liveRuleTable G :=
      Finset.mem_filter.mpr ⟨(G.exactRules p).mpr (LiveRule.legal G hq),hq⟩
    refine Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,?_⟩
    cases r with
    | mk X r =>
      cases X with
      | mk X hX =>
        change r=shape G q hq at hShape
        change (⟨(⟨X,hX⟩ : Retained G),shape G q hq⟩ : RuleId (grammar G)) = ⟨⟨X,hX⟩,r⟩
        exact congrArg (Sigma.mk (⟨X,hX⟩ : Retained G)) hShape.symm

noncomputable def trim (h : G.lang.Nonempty) : CountedMCFG A (Retained G) where
  grammar := grammar G
  start := ⟨G.start,by
    obtain ⟨w,t,hw⟩ := h
    exact live_start G t⟩
  rootFan := G.rootFan
  ruleTable := trimTable G
  exactRules := trimTable_exact G

theorem trim_lang (h : G.lang.Nonempty) : (trim G h).lang=G.lang := by
  ext w
  constructor
  · rintro ⟨t,hw⟩
    obtain ⟨a,ha⟩ := lower_tree G t
    refine ⟨a,?_⟩
    simpa only [ha] using hw
  · rintro ⟨t,hw⟩
    let a := lift G t (AllUsed.of_root G t)
    have ha := lift_eval G t (AllUsed.of_root G t)
    refine ⟨a,?_⟩
    change (a.eval (Fin.cast G.rootFan.symm 0)).val=w
    change a.eval=t.eval at ha
    rw [ha]
    exact hw

theorem trim_each_label (h : G.lang.Nonempty) : (trim G h).UsesAllLabels := by
  rintro ⟨X,r,hLive⟩
  exact ⟨shape G r hLive,shape_legal G r hLive⟩

theorem trim_rank (h : G.lang.Nonempty) {k : ℕ} (hRank : G.RuleRankLE k) :
    (trim G h).RuleRankLE k := by
  intro X r hR
  obtain ⟨q,hq,rfl⟩ := hR
  exact hRank X.val q (LiveRule.legal G hq)

theorem trim_thick_of_live (h : G.lang.Nonempty) {T : ℕ}
    (hT : ∀ X (r : Shape A N G.grammar.fan X), LiveRule G r →
      ∃ t : Tree G.grammar G.start, MCFG.Uses r t ∧ t.weight≤T) :
    ThicknessLE (trim G h).grammar (trim G h).start T := by
  intro X r hR
  obtain ⟨q,hq,rfl⟩ := hR
  obtain ⟨t,hUse,hLen⟩ := hT X.val q hq
  let a := lift G t (AllUsed.of_root G t)
  have ha := lift_eval G t (AllUsed.of_root G t)
  refine ⟨a,lift_uses G hq hUse (AllUsed.of_root G t),?_⟩
  change TupleContext.totalLength a.eval ≤ T
  change a.eval=t.eval at ha
  exact ha.symm ▸ hLen

theorem trim_thick_exists (h : G.lang.Nonempty) :
    ∃ T>0, ThicknessLE (trim G h).grammar (trim G h).start T := by
  classical
  have some_witness (q : {p : RuleId G.grammar // p∈liveRuleTable G}) :
      ∃ t : Tree G.grammar G.start, MCFG.Uses q.val.2 t :=
    (Finset.mem_filter.mp q.property).2
  choose witness hUse using some_witness
  let T := 1+∑ q∈(liveRuleTable G).attach,(witness q).weight
  refine ⟨T,by dsimp only [T]; omega,trim_thick_of_live G h ?_⟩
  intro X r hr
  let p : RuleId G.grammar := ⟨X,r⟩
  have hp : p∈liveRuleTable G := Finset.mem_filter.mpr ⟨(G.exactRules p).mpr (LiveRule.legal G hr),hr⟩
  let q : {p : RuleId G.grammar // p∈liveRuleTable G} := ⟨p,hp⟩
  refine ⟨witness q,hUse q,?_⟩
  exact (Finset.single_le_sum (f:=fun q => (witness q).weight) (fun _ _ => Nat.zero_le _)
    (Finset.mem_attach _ q)).trans (Nat.le_add_left ..)

noncomputable instance [Fintype N] : Fintype (Retained G) := by
  classical
  exact Subtype.fintype _

theorem trim_size [Fintype N] (h : G.lang.Nonempty) : (trim G h).g≤G.g := by
  classical
  have hr (q : {p : RuleId G.grammar // p∈liveRuleTable G}) :
      ruleCost (keptRule G q) = ruleCost q.val := rfl
  have hSum : (∑ r∈trimTable G,ruleCost r)≤∑ r∈G.ruleTable,ruleCost r := by
    change (∑ r∈(liveRuleTable G).attach.image (keptRule G),ruleCost r) ≤ _
    calc
      _ ≤ ∑ q∈(liveRuleTable G).attach,ruleCost (keptRule G q) :=
        Finset.sum_image_le_of_nonneg (f:=ruleCost) (fun _ _ => Nat.zero_le _)
      _ = ∑ q∈(liveRuleTable G).attach,ruleCost q.val := Finset.sum_congr rfl (fun q _ => hr q)
      _ = ∑ q∈liveRuleTable G,ruleCost q := Finset.sum_attach _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hCard : Fintype.card (Retained G)≤Fintype.card N :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact max_le_max le_rfl (Nat.add_le_add hCard hSum)

end P13.MCFG.Successful
