import P13.PrintedTrimGap
import P13.InternalClasses

/-! The two witness assertions in the new geometry lemma. The
nonterminal-trim hypothesis is explicit: checking every rule is
not a substitute for checking every declared label. -/
namespace P13.MCFG.Geometry
open P11.FixedTyping P13.Lower P13.TupleContext

variable {A N : Type*} {G : Grammar A N}

theorem rule_letters_le_use {X Y : N} {r : Shape A N G.fan X} {t : Tree G Y}
    (h : Uses r t) : letters (List.ofFn r.template.body).flatten≤t.weight := by
  induction h with
  | root hr kids =>
    rw [Tree.weight,Tree.node_weight]
    omega
  | @down Y q hr kids j h ih =>
    exact ih.trans (Tree.child_weight_le q hr kids j)

theorem rule_letters_le_thickness {start X : N} {T : ℕ} (hT : ThicknessLE G start T)
    (r : Shape A N G.fan X) (hr : r∈G.rules X) :
    letters (List.ofFn r.template.body).flatten≤T := by
  obtain ⟨t,hUse,hlen⟩ := hT X r hr
  exact (rule_letters_le_use hUse).trans hlen

private theorem used_rule_legal {X Y : N} {r : Shape A N G.fan X} {t : Tree G Y}
    (h : Uses r t) : r∈G.rules X := by
  induction h with
  | root hr _ => exact hr
  | down _ _ ih => exact ih

theorem label_trim_uses_all (C : CountedMCFG A N) (h : PrintedTrimGap.LabelTrim C.grammar C.start) :
    C.UsesAllLabels := by
  intro X
  obtain ⟨r,t,hr⟩ := h X
  exact ⟨r,used_rule_legal hr⟩

def rootHole {d : ℕ} (h : d=1) : TupleContext A d :=
  h.symm ▸ (⟨1,Fin.elim0,1⟩ : TupleContext A 1)

theorem rootHole_length {d : ℕ} (h : d=1) : (rootHole (A:=A) h).exteriorLength=0 := by
  subst d
  simp [rootHole,exteriorLength,afterHole]

theorem rootHole_fills {d : ℕ} (h : d=1) (x : Tuple A d) :
    (rootHole h).fill x=(x (Fin.cast h.symm 0)).val := by
  subst d
  simp [rootHole,fill_one]

theorem rootHole_accepts (C : CountedMCFG A N) (t : Tree C.grammar C.start) :
    (rootHole C.rootFan).accepts C.lang t.eval := by
  unfold accepts CountedMCFG.lang
  exact ⟨t,(rootHole_fills C.rootFan t.eval).symm⟩

/-- A common context for all derivations of each label. The start
context is exactly the single hole, rather than an arbitrary
short context. Existential choice concerns the grammar, not types. -/
theorem short_common_contexts (C : CountedMCFG A N) {T : ℕ}
    (hT : ThicknessLE C.grammar C.start T) (hGood : C.grammar.Good)
    (hLabel : PrintedTrimGap.LabelTrim C.grammar C.start) :
    ∃ E : (X : N)→TupleContext A (C.grammar.fan X),
      E C.start=rootHole C.rootFan ∧
      (∀ X,(E X).exteriorLength≤T) ∧
      (∀ X (u : Tree C.grammar X),(E X).accepts C.lang u.eval) := by
  classical
  have h (X : N) := actual_short_exterior C hT hGood (label_trim_uses_all C hLabel) X
  choose D hD hAcc using h
  let E (X : N) : TupleContext A (C.grammar.fan X) :=
    if e : X=C.start then e.symm ▸ rootHole C.rootFan else D X
  refine ⟨E,by simp [E],?_,?_⟩
  · intro X
    by_cases e : X=C.start
    · subst X; simp [E,rootHole_length]
    · simpa [E,e] using hD X
  · intro X u
    by_cases e : X=C.start
    · subst X; simpa [E] using rootHole_accepts C u
    · simpa [E,e] using hAcc X u

end P13.MCFG.Geometry
