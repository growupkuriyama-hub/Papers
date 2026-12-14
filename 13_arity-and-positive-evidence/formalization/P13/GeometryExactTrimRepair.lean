import P13.GeometryPruning
import P13.GeometryIntervals

/-! Exact least thickness and uniform short witnesses, with the
printed rule-trim convention repaired by successful-use pruning. -/
namespace P13.MCFG.Geometry
open P11.FixedTyping P13.Lower P13.TupleContext P13.MCFG.Successful
open PrintedTrimGap

variable {A N : Type*}

/-- Retain the manuscript's max-with-one convention. The proof
of the numerical comparison does not use good-rule geometry. -/
def PositiveThickness (C : CountedMCFG A N) (T : ℕ) : Prop :=
  1 ≤ T ∧ ThicknessLE C.grammar C.start T

theorem positive_thickness_mono (C : CountedMCFG A N) {T U : ℕ}
    (hT : PositiveThickness C T) (h : T≤U) : PositiveThickness C U := by
  refine ⟨hT.1.trans h,?_⟩
  intro X r hr
  obtain ⟨t,hu,ht⟩ := hT.2 X r hr
  exact ⟨t,hu,ht.trans h⟩

theorem exact_geometry_thickness [Fintype N] (C : CountedMCFG A N)
    (hR : RuleTrim C.grammar C.start) (hV : LabelTrim C.grammar C.start) :
    ∃ (P : ShortPlan C.grammar) (T : ℕ),
      (∀ U, PositiveThickness C U ↔ T≤U) ∧
      let τ := (Finset.univ : Finset N).sup P.τ
      τ≤T ∧ T≤C.g*(1+τ) := by
  classical
  obtain ⟨P,hUpper⟩ := label_and_rule_trim_bound C hR hV
  let τ := (Finset.univ : Finset N).sup P.τ
  have hBudget : PositiveThickness C (C.g*(1+τ)) := by
    refine ⟨?_,hUpper⟩
    have hg : 1≤C.g := le_max_left _ _
    simpa only [one_mul] using Nat.mul_le_mul hg (show 1≤1+τ by omega)
  have ex : ∃ T, PositiveThickness C T := ⟨_,hBudget⟩
  let T := Nat.find ex
  have hT : PositiveThickness C T := Nat.find_spec ex
  refine ⟨P,T,fun U => ⟨Nat.find_min' ex,positive_thickness_mono C hT⟩,?_,?_⟩
  · exact label_trim_parameter_le_thickness hV P hT.2
  · exact Nat.find_min' ex hBudget

theorem pruned_positive_thickness_iff (C : CountedMCFG A N) (h : C.lang.Nonempty)
    (hR : RuleTrim C.grammar C.start) (T : ℕ) :
    PositiveThickness (trim C h) T ↔ PositiveThickness C T :=
  and_congr_right fun _ => pruned_thickness_iff C h hR T

/-- With rule trim, the extra hypothesis is exactly productivity
of every declared name, or equivalently having a rule at every name. -/
theorem label_trim_iff_has_all_heads (C : CountedMCFG A N)
    (hR : RuleTrim C.grammar C.start) :
    LabelTrim C.grammar C.start ↔ C.UsesAllLabels :=
  ⟨label_trim_uses_all C,fun h X => by
    obtain ⟨r,hr⟩ := h X
    obtain ⟨t,hUse⟩ := hR X r hr
    exact ⟨r,t,hUse⟩⟩

theorem label_trim_iff_productive (C : CountedMCFG A N)
    (hR : RuleTrim C.grammar C.start) :
    LabelTrim C.grammar C.start ↔ ∀ X, Nonempty (Tree C.grammar X) := by
  refine ⟨label_trim_productive,?_⟩
  intro h
  apply (label_trim_iff_has_all_heads C hR).mpr
  intro X
  obtain ⟨t⟩ := h X
  cases t with
  | node r hr _ => exact ⟨r,hr⟩

/-- Rule trim alone allows unused names. Discard them first; the resulting
grammar has all the original successful words and the exact original
thickness, and now every declared name has a short common context. -/
theorem geometry_after_pruning [Fintype N] (C : CountedMCFG A N) (h : C.lang.Nonempty)
    (hG : C.grammar.Good) (hR : RuleTrim C.grammar C.start) :
    let C' := trim C h
    C'.lang=C.lang ∧ C'.g≤C.g ∧ C'.grammar.Good ∧
    RuleTrim C'.grammar C'.start ∧ LabelTrim C'.grammar C'.start ∧
    ∃ (P : ShortPlan C'.grammar) (T : ℕ) (E : (X : Retained C)→TupleContext A (C'.grammar.fan X)),
      (∀ U, PositiveThickness C U ↔ T≤U) ∧
      (let τ := (Finset.univ : Finset (Retained C)).sup P.τ
       τ≤T ∧ T≤C'.g*(1+τ)) ∧
      (∀ X (r : Shape A N C.grammar.fan X), r∈C.grammar.rules X →
        letters (List.ofFn r.template.body).flatten≤T) ∧
      E C'.start=rootHole C'.rootFan ∧
      (∀ X,(E X).exteriorLength≤T) ∧
      (∀ X (u : Tree C'.grammar X),(E X).accepts C.lang u.eval) := by
  let C' := trim C h
  obtain ⟨hL,hSize,hGood,hRule,hLabel,_,_⟩ := prune_only_unused C h hG hR
  obtain ⟨P,T,hLeast,hBounds⟩ := exact_geometry_thickness C' hRule hLabel
  have hT : PositiveThickness C' T := (hLeast _).mpr le_rfl
  have hOrig : PositiveThickness C T := (pruned_positive_thickness_iff C h hR T).mp hT
  obtain ⟨E,hRoot,hExt,hAcc⟩ := short_common_contexts C' hT.2 hGood hLabel
  refine ⟨hL,hSize,hGood,hRule,hLabel,P,T,E,?_,hBounds,?_,hRoot,hExt,?_⟩
  · intro U
    exact (pruned_positive_thickness_iff C h hR U).symm.trans (hLeast U)
  · exact fun _ r hr => rule_letters_le_thickness hOrig.2 r hr
  · intro X u
    rw [←hL]
    exact hAcc X u

/-- The corrected printed definition of trim includes both hypotheses.
Together with `addressed_node_intervals`, this checks all parts of
the current geometry lemma without preprocessing the input. -/
theorem corrected_geometry_short_witnesses [Fintype N] (C : CountedMCFG A N)
    (hG : C.grammar.Good) (hR : RuleTrim C.grammar C.start)
    (hV : LabelTrim C.grammar C.start) :
    ∃ (P : ShortPlan C.grammar) (T : ℕ) (E : (X : N)→TupleContext A (C.grammar.fan X)),
      (∀ U, PositiveThickness C U ↔ T≤U) ∧
      (let τ := (Finset.univ : Finset N).sup P.τ
       τ≤T ∧ T≤C.g*(1+τ)) ∧
      (∀ X (r : Shape A N C.grammar.fan X), r∈C.grammar.rules X →
        letters (List.ofFn r.template.body).flatten≤T) ∧
      E C.start=rootHole C.rootFan ∧
      (∀ X,(E X).exteriorLength≤T) ∧
      (∀ X (u : Tree C.grammar X),(E X).accepts C.lang u.eval) := by
  obtain ⟨P,T,hLeast,hBounds⟩ := exact_geometry_thickness C hR hV
  have hT := ((hLeast T).mpr le_rfl).2
  obtain ⟨E,hRoot,hShort,hAccept⟩ := short_common_contexts C hT hG hV
  exact ⟨P,T,E,hLeast,hBounds,fun _ r hr => rule_letters_le_thickness hT r hr,
    hRoot,hShort,hAccept⟩

end P13.MCFG.Geometry
