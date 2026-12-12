import P11.TransitionInductiveCounting

namespace P11.FixedTyping.LabelledGraph.Stream.Smoke

private def advance (_ : Bool) (_ : Unit) : Bool := true
private def edge (_ : Bool) (t : Bool) : Bool := t
private theorem he (p q : Bool) : edge p q = true ↔ HasArc advance p q := by
  exact ⟨fun h => ⟨(),h.symm⟩,fun ⟨_,h⟩ => h.symm⟩

private theorem allStates (p : Bool) : p ∈ ([false,true] : List Bool) := by cases p <;> simp

private theorem noReturn : ¬ Reach advance true false := by
  rintro ⟨w,hw⟩
  have h (l : List Unit) : read advance true l = true := by
    induction l with
    | nil => rfl
    | cons a w ih => exact ih
  rw [h] at hw
  contradiction

example : ∃ c, Counts advance true edge [false,true] 1 c ∧
    Survey advance true 1 (fun q => decide (q=false)) [false,true] c false :=
  (nonreach_iff_counting advance true false edge he [false,true] (by decide) allStates).mp noReturn

-- In the other direction the correct census cannot certify absence.
example : ¬ ∃ c, Counts advance false edge [false,true] 1 c ∧
    Survey advance false 1 (fun q => decide (q=true)) [false,true] c false := by
  intro h
  exact (nonreach_iff_counting advance false true edge he [false,true] (by decide) allStates).mpr
    h ⟨[()],rfl⟩

private def resets (p : Fin 2) (a : Fin 3) : Fin 2 := if a=2 then 0 else p

example : VerifiesFailure resets 3 := by
  refine ⟨(0,1),by decide,0,0,1,by decide,?_,?_,?_⟩
  · exact .stop _
  · exact .stop _
  · exact .move 2 (.stop _)

end P11.FixedTyping.LabelledGraph.Stream.Smoke
