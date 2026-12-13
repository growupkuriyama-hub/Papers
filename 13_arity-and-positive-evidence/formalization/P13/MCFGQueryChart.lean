import P13.MCFGChartEntries
import P13.MCFGPostorder

/-! Connect the executable finite query chart to actual positive
MCFG derivations in both directions. The query chart is independent
of any substitution assumption on the grammar's language. -/
namespace P13.MCFG.QueryChart
open P11.FixedTyping P13.Lower P13.MCFG.FanOne P13.MCFG.Substring
open P13.FiniteRuleChart

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
variable (G : CountedMCFG A N) (w : Word A)
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [Fintype N] in
theorem proves_tree {e : Entry G w} (hp : Proves (table G w) e) :
    ∃ t : Tree G.grammar e.1, t.eval=value w e.2 := by
  classical
  induction hp with
  | @rule p hp sub ih =>
    obtain ⟨r,hr,xs,hC,rfl⟩ := (table_exact G w).mp hp
    have hasChild (i : Fin r.2.rank) :
        ∃ t : Tree G.grammar (r.2.child i), t.eval=value w (xs i) := by
      exact ih _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    choose kids hKids using hasChild
    refine ⟨.node r.2 ((G.exactRules r).mp hr) kids,?_⟩
    change r.2.template.eval (fun i => (kids i).eval) =
      value w (store w (produced G w r xs) hC)
    rw [store_value]
    exact congrArg r.2.template.eval (funext hKids)

omit [Fintype N] in
theorem tree_proves {X : N} (t : Tree G.grammar X)
    (ht : ∀ i, (t.eval i).val∈Substring.words w) :
    Proves (table G w) ⟨X,store w t.eval ht⟩ := by
  induction t with
  | @node X r hR kids ih =>
    let p : RuleId G.grammar := ⟨X,r⟩
    have hP : p∈G.ruleTable := (G.exactRules p).mpr hR
    have factor_child (i : Fin r.rank) (j : Fin (G.grammar.fan (r.child i))) :
        ((kids i).eval j).val∈Substring.words w := by
      obtain ⟨k,hF⟩ := child_component_factor r.template (fun i => (kids i).eval) i j
      exact words_exact.mpr (hF.trans (words_exact.mp (ht k)))
    let xs : Choice G w p := fun i => store w (kids i).eval (factor_child i)
    have hYield : produced G w p xs=(Tree.node r hR kids).eval := by
      apply congrArg r.template.eval
      funext i
      exact store_value w _ _
    have hCan : CanStore G w p xs := by
      unfold CanStore
      rw [hYield]
      exact ht
    have hStep : instanceRule G w p xs hCan∈table G w :=
      (table_exact G w).mpr ⟨p,hP,xs,hCan,rfl⟩
    have hProof : Proves (table G w) (instanceRule G w p xs hCan).head := by
      apply Proves.rule hStep
      intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact ih i (factor_child i)
    have he : (instanceRule G w p xs hCan).head=⟨X,store w (Tree.node r hR kids).eval ht⟩ := by
      apply congrArg (Sigma.mk X)
      apply value_injective w
      rw [store_value,store_value]
      exact hYield
    exact he ▸ hProof

omit [DecidableEq A] [DecidableEq N] [Fintype N] in
private theorem query_pos {w : Word A} (h : w∈G.lang) : w≠1 := by
  obtain ⟨t,rfl⟩ := h
  exact (t.eval (Fin.cast G.rootFan.symm 0)).property

def rootEntry (hw : w≠1) : Entry G w :=
  ⟨G.start,store w (fun _ => ⟨w,hw⟩) (fun _ => words_exact.mpr (Factor.refl w))⟩

def accepts : Bool :=
  if hw : w=1 then false else decideDerivable (chartSpace G w) (table G w) (rootEntry G w hw)

theorem correct : accepts G w=true ↔ w∈G.lang := by
  by_cases hw : w=1
  · rw [accepts,dif_pos hw,Bool.false_eq_true,false_iff]
    exact fun h => query_pos G h hw
  · rw [accepts,dif_neg hw,decide_correct (chartSpace G w) (table G w) (fun _ _ => Finset.mem_univ _) _]
    constructor
    · intro hp
      obtain ⟨t,ht⟩ := proves_tree G w hp
      refine ⟨t,?_⟩
      change (t.eval (Fin.cast G.rootFan.symm 0)).val=w
      rw [ht]
      rfl
    · rintro ⟨t,ht⟩
      have hx (i : Fin (G.grammar.fan G.start)) : i=Fin.cast G.rootFan.symm 0 := by
        apply Fin.ext
        have hi : i.val<1 := G.rootFan ▸ (show i.val<G.grammar.fan G.start from i.isLt)
        change i.val=0
        omega
      have he : t.eval=(fun _ => ⟨w,hw⟩) := by
        funext i
        apply Subtype.ext
        rw [hx i]
        exact ht
      have hF : ∀ i, (t.eval i).val∈Substring.words w := by
        rw [he]
        exact fun _ => words_exact.mpr (Factor.refl w)
      have hg : (⟨G.start,store w t.eval hF⟩ : Entry G w)=rootEntry G w hw := by
        apply congrArg (Sigma.mk G.start)
        apply value_injective w
        rw [store_value,store_value]
        exact he
      exact hg ▸ tree_proves G w t hF

/-- The empty word is a separate bit. It does not enlarge the
positive chart or require empty stored components. -/
def acceptsWithEmpty (allowEmpty : Bool) : Bool :=
  if w=1 then allowEmpty else accepts G w

theorem correctWithEmpty (allowEmpty : Bool) :
    acceptsWithEmpty G w allowEmpty=true ↔ w∈G.lang ∨ (w=1 ∧ allowEmpty=true) := by
  by_cases h : w=1
  · have hNo : w∉G.lang := fun hm => query_pos G hm h
    rw [acceptsWithEmpty,if_pos h]
    simp only [hNo,false_or]
    exact ⟨fun hb => ⟨h,hb⟩,And.right⟩
  · rw [acceptsWithEmpty,if_neg h,correct]
    simp only [h,false_and,or_false]

end P13.MCFG.QueryChart
