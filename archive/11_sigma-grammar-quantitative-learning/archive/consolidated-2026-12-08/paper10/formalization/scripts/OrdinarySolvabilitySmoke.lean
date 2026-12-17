import P10.OrdinarySolvability
import P10.ConjunctionCertificate

open P10

private def projection : Algebra (semigroupSignature Bool) Bool :=
  namedBinaryObserver (fun x _ => x)

private theorem projection_eval {H : Type}
    (p : RankedPolynomial (semigroupSignature Bool) Bool H) :
    (∃ c, ∀ v, p.value projection v = c) ∨ (∃ i, ∀ v, p.value projection v = v i) := by
  induction p with
  | param p => exact Or.inl ⟨p,fun _ => rfl⟩
  | var i => exact Or.inr ⟨i,fun _ => rfl⟩
  | node f cs ih =>
    cases f with
    | some p => exact Or.inl ⟨p,fun _ => rfl⟩
    | none => exact ih 0

example : OrdinarySolvable projection := by
  let e := ObserverCongruence.total projection
  have he : RankedCentral projection Eq e.eqv.r := by
    intro H _ _ p U v v' w w' _ _ h
    obtain ⟨c,hc⟩ | ⟨i,hi⟩ := projection_eval p
    · rw [hc,hc]
    · simp only [hi] at h ⊢
      by_cases hiU : i ∈ U
      · simpa only [hiU,if_true] using h
      · simp [hiU]
  let d : ObserverCongruence projection :=
    ⟨⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩,fun f v w h => congrArg (projection.op f) (funext h)⟩
  exact ⟨1,fun _ _ h => h d he⟩

example : ¬ OrdinarySolvable (namedBinaryObserver andThreeTable) := by
  intro h
  have hpoly := h.polynomialTyped 2 (by decide) semigroupSignature_arity_le
  exact hpoly.no_conjunctiveContext 2 semigroupSignature_arity_le andThree_checker_proves_conjunctive
