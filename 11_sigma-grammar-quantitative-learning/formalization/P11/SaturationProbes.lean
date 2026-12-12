import P11.Saturation

/-! An executable reference meter of clause visits for the same
fixed-point loop. One filter pass visits every clause; the meter
does not charge the individual operations for a visit. -/
namespace P11.Saturation

variable {A : Type*} [DecidableEq A]

/-- Count the worst-case visits of the clause filter. The set update
is the actual one used by the Boolean chart. -/
def closeVisits (R : Finset (Clause A)) : ℕ → Finset A → Finset A × ℕ
  | 0, s => (s,0)
  | n+1, s =>
    let t := next R s
    if t=s then (s,R.card)
    else
      let p := closeVisits R n t
      (p.1,R.card+p.2)

theorem closeVisits_eq (R : Finset (Clause A)) (fuel : ℕ) (s : Finset A) :
    (closeVisits R fuel s).1 = closeFrom R fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [closeVisits,closeFrom]
    split <;> simp_all

theorem closeVisits_count (R : Finset (Clause A)) (fuel : ℕ) (s : Finset A) :
    (closeVisits R fuel s).2 ≤ fuel*R.card := by
  induction fuel generalizing s with
  | zero => simp [closeVisits]
  | succ n ih =>
    simp only [closeVisits,Nat.add_mul,Nat.one_mul]
    split
    · exact Nat.le_add_left _ _
    · rw [Nat.add_comm]
      exact Nat.add_le_add (ih _) (Nat.le_refl _)

theorem chartVisits_bound (R : Finset (Clause A)) (U : Finset A) :
    (closeVisits R U.card ∅).1 = chart R U ∧
      (closeVisits R U.card ∅).2 ≤ U.card*R.card :=
  ⟨closeVisits_eq _ _ _,closeVisits_count _ _ _⟩

end P11.Saturation
