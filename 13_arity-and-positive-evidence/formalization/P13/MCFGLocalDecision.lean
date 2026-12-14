import P13.MCFGAnnotation
import Mathlib.Data.Fintype.Pi

/-! Decide an annotated row by finite search on local states.
Child variables have fixed endpoint pairs. -/
namespace P13.MCFG.LocalRun
variable {A Q : Type*} [Fintype Q] [DecidableEq Q] {k : ℕ} {arity : Fin k→ℕ}
variable (edge : Q→A→Q→Prop) [∀ p a q, Decidable (edge p a q)] (jump : Var arity→Q×Q)

def decideLocal (p : Q) : (ps : List (Symbol A arity)) → (q : Q) → Decidable (LocalRun edge jump p ps q)
  | [], q => decidable_of_iff (p=q) (by
      constructor
      · intro h; subst q; exact .nil p
      · intro h; cases h; rfl)
  | Sum.inl a::ps, q =>
    letI (r : Q) := decideLocal r ps q
    decidable_of_iff (∃ r, edge p a r ∧ LocalRun edge jump r ps q) (by
      constructor
      · rintro ⟨r,hE,hR⟩; exact .cons hE hR
      · intro h; cases h with | cons hE hR => exact ⟨_,hE,hR⟩)
  | Sum.inr v::ps, q =>
    letI := decideLocal (jump v).2 ps q
    decidable_of_iff (p=(jump v).1 ∧ LocalRun edge jump (jump v).2 ps q) (by
      constructor
      · rintro ⟨h,hR⟩; subst p; exact .child hR
      · intro h; cases h with | child hR => exact ⟨rfl,hR⟩)
termination_by ps => ps.length

instance decLocal (p q : Q) (ps : List (Symbol A arity)) :
    Decidable (LocalRun edge jump p ps q) := decideLocal edge jump p ps q

end P13.MCFG.LocalRun
