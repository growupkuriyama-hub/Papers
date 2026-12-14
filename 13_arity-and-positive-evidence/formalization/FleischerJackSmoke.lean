import P13.DiagnosticSupport.FleischerJack

open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.FleischerJack

private def yesDFA (q : Fin 2) (_ : Fin 1) : Fin 2 := if q=0 then 1 else q
private def noDFA (q : Fin 2) (_ : Fin 1) : Fin 2 := q
private def accepts (q : Fin 2) : Bool := q=1
private def u : List (Label 2 1) := [.inl (0,0)]
private def b : Label 2 1 := .inr false
private def b' : Label 2 1 := .inr true
private def w := u++[b]
private def v := u++[b']

#guard w++v != v++w
#guard read (transition yesDFA 0 accepts) (initial 0) w == initial 0
#guard read (transition yesDFA 0 accepts) (initial 0) v == initial 0
#guard read (transition noDFA 0 accepts) (initial 0) (w++w) == none
#guard read (transition noDFA 0 accepts) (some (1,0)) (v++v) == none
#guard table yesDFA 0 accepts 0 0 == 0

example : ¬ TableCondition (table yesDFA 0 accepts) := by
  intro h
  exact (table_condition_iff_empty yesDFA 0 accepts rfl).mp h ⟨[0],rfl⟩

example : TableCondition (table noDFA 0 accepts) := by
  apply (table_condition_iff_empty noDFA 0 accepts rfl).mpr
  rintro ⟨w,hw⟩
  have h (z : List (Fin 1)) : read noDFA 0 z=0 := by
    induction z with
    | nil => rfl
    | cons a z ih => exact ih
  rw [h] at hw
  cases hw
