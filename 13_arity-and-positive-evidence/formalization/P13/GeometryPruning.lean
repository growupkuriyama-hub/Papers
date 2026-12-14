import P13.GeometryShortWitnesses
import P13.MCFGTrimCounted

/-! A verified way to repair a rule-trim presentation with unused,
ruleless declared labels. Successful-use pruning keeps exactly the
old rule heads, gives both forms of trim, and preserves the set of
possible ordinary rule-thickness bounds. It does not make the
printed geometry lemma true before pruning. -/
namespace P13.MCFG.Geometry
open P11.FixedTyping P13.Lower P13.TupleContext P13.MCFG.Successful

variable {A N : Type*} (C : CountedMCFG A N)

theorem live_label_iff_has_rule (hR : PrintedTrimGap.RuleTrim C.grammar C.start) (X : N) :
    LiveLabel C X ↔ ∃ r : Shape A N C.grammar.fan X, r∈C.grammar.rules X :=
  ⟨fun ⟨r,hr⟩ => ⟨r,LiveRule.legal C hr⟩,fun ⟨r,hr⟩ => ⟨r,hR X r hr⟩⟩

theorem pruned_rule_trim (h : C.lang.Nonempty) :
    PrintedTrimGap.RuleTrim (trim C h).grammar (trim C h).start := by
  intro X r hr
  obtain ⟨q,hq,rfl⟩ := hr
  obtain ⟨t,hUse⟩ := hq
  exact ⟨lift C t (AllUsed.of_root C t),lift_uses C ⟨t,hUse⟩ hUse (AllUsed.of_root C t)⟩

theorem pruned_label_trim (h : C.lang.Nonempty) :
    PrintedTrimGap.LabelTrim (trim C h).grammar (trim C h).start := by
  intro X
  obtain ⟨r,hr⟩ := trim_each_label C h X
  obtain ⟨t,hUse⟩ := pruned_rule_trim C h X r hr
  exact ⟨r,t,hUse⟩

def forgetShape {X : Retained C} (r : Shape A (Retained C) (Successful.grammar C).fan X) :
    Shape A N C.grammar.fan X.val where
  rank := r.rank
  child i := (r.child i).val
  template := r.template

theorem forget_shape {X : N} (r : Shape A N C.grammar.fan X) (hr : LiveRule C r) :
    forgetShape C (shape C r hr)=r := by cases r; rfl

theorem forget_shape_legal {X : Retained C} (r : Shape A (Retained C) (Successful.grammar C).fan X)
    (h : r∈(Successful.grammar C).rules X) : forgetShape C r∈C.grammar.rules X.val := by
  obtain ⟨q,hq,rfl⟩ := h
  rw [forget_shape]
  exact LiveRule.legal C hq

def forgetTree : {X : Retained C}→Tree (Successful.grammar C) X→Tree C.grammar X.val
  | _,.node r hr children =>
    .node (forgetShape C r) (forget_shape_legal C r hr) (fun i => forgetTree (children i))

theorem forget_tree_eval {X : Retained C} (t : Tree (Successful.grammar C) X) :
    (forgetTree C t).eval=t.eval := by
  induction t with
  | node r h kids ih =>
    change r.template.eval (fun j => (forgetTree C (kids j)).eval)=r.template.eval (fun j => (kids j).eval)
    exact congrArg r.template.eval (funext ih)

theorem forget_tree_uses {X Y : Retained C} {r : Shape A (Retained C) (Successful.grammar C).fan X}
    {t : Tree (Successful.grammar C) Y} (h : Uses r t) :
    Uses (forgetShape C r) (forgetTree C t) := by
  induction h with
  | root hr kids => exact .root (forget_shape_legal C r hr) _
  | down j _ ih => exact .down j ih

theorem pruned_thickness_iff (h : C.lang.Nonempty) (hR : PrintedTrimGap.RuleTrim C.grammar C.start)
    (T : ℕ) : ThicknessLE (trim C h).grammar (trim C h).start T ↔ ThicknessLE C.grammar C.start T := by
  constructor
  · intro ht X r hr
    have hLive : LiveRule C r := hR X r hr
    obtain ⟨t,hUse,hLen⟩ := ht _ (shape C r hLive) (shape_legal C r hLive)
    have hOld := forget_tree_uses C hUse
    rw [forget_shape] at hOld
    refine ⟨forgetTree C t,hOld,?_⟩
    change totalLength (forgetTree C t).eval≤T
    rw [forget_tree_eval]
    exact hLen
  · intro ht
    exact trim_thick_of_live C h (fun _ r hLive => ht _ r (LiveRule.legal C hLive))

theorem prune_only_unused [Fintype N] (h : C.lang.Nonempty) (hG : C.grammar.Good)
    (hR : PrintedTrimGap.RuleTrim C.grammar C.start) :
    let C' := trim C h
    C'.lang=C.lang ∧ C'.g≤C.g ∧ C'.grammar.Good ∧
    PrintedTrimGap.RuleTrim C'.grammar C'.start ∧ PrintedTrimGap.LabelTrim C'.grammar C'.start ∧
    (∀ T, ThicknessLE C'.grammar C'.start T ↔ ThicknessLE C.grammar C.start T) ∧
    (∀ X, LiveLabel C X ↔ ∃ r : Shape A N C.grammar.fan X, r∈C.grammar.rules X) :=
  ⟨trim_lang C h,trim_size C h,good C hG,pruned_rule_trim C h,pruned_label_trim C h,
    pruned_thickness_iff C h hR,live_label_iff_has_rule C hR⟩

end P13.MCFG.Geometry
