import P11

namespace P11.FixedTyping.WordDiagnosticSmoke

open LabelledGraph

local instance : Semigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc

private def K : MinimalIdeal Bool where
  carrier := {false}
  nonempty := ⟨false, rfl⟩
  mul_mem_left := by
    intro x y hy
    change y = false at hy
    subst y
    cases x <;> rfl
  mul_mem_right := by
    intro x y hx
    change x = false at hx
    subst x
    rfl
  least := by
    rintro I ⟨x, hx⟩ hl _ y hy
    change y = false at hy
    subst y
    exact hl (x := false) hx

private def T : ReadingAction Bool Bool where
  act t q := t && q
  act_mul x y q := by cases x <;> cases y <;> cases q <;> rfl
  faithful := by
    intro a b h
    have hh := congrFun h true
    simpa using hh

private def s : PosWord (Fin 3) →ₙ* Bool := typingOfLetters (· != 2) false

private theorem onto : Function.Surjective s := by
  intro q
  cases q
  · exact ⟨letter 2, rfl⟩
  · exact ⟨letter 0, rfl⟩

/-- Both neutral letters are parallel labelled self-loops at the pair,
and the remaining letter sends the pair to the diagonal. -/
private theorem branchWitness :
    ∃ p, Mergeable (T.step s) p ∧ InternalBranch (pairStep (T.step s)) p := by
  refine ⟨(false, true), ⟨by decide, false, [2], rfl⟩, 0, 1, by decide, ?_, ?_⟩
  · exact ⟨[], rfl⟩
  · exact ⟨[], rfl⟩

example : ¬ FibreCondition K s :=
  (T.fibreCondition_failure_iff_pair_branch K s onto).mpr branchWitness

example (p q : WithOne Bool) : p * (false : WithOne Bool) * q ≠ (true : WithOne Bool) :=
  no_return_through_proper_idempotent (e := true) (f := false) rfl
    ⟨rfl, by decide, rfl, rfl⟩ p q

example : ∃ t : PosWord (Fin 3) →ₙ* Bool, Function.Surjective t ∧
    ¬ FibreCondition K t :=
  exists_onto_typing_not_fibreCondition K (e := true) rfl (by intro h; change true = false at h; cases h) (by decide)

-- The same negative instance has a certificate in the actual positive-word type.
example : ∃ (e : Bool) (x y : PosWord (Fin 3)), e * e = e ∧ e ∉ K.carrier ∧
    s x = e ∧ s y = e ∧ x.val.length ≤ 2 * Fintype.card Bool ∧
    y.val.length ≤ 2 * Fintype.card Bool ∧ x.val * y.val ≠ y.val * x.val :=
  Cayley.short_failure_certificate K s onto
    ((T.fibreCondition_failure_iff_pair_branch K s onto).mpr branchWitness)

end P11.FixedTyping.WordDiagnosticSmoke
