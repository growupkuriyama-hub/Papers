import P11.LowerBinaryRepresentative

/-! The representative side of Theorem B uses the number of actual
rules and RHS positions, not the size of an ambient type of names. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid
universe u
variable {A : Type u} {N S : Type*} [Fintype A] [Semigroup S] [Fintype S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

omit [Fintype A] in
private theorem Trail.reach_of_productive {G : NullableBinaryCFG N A}
    (productive : ∀ X, Nonempty (G.Parse X)) {X : N} (p : G.Trail X) : G.Reach X := by
  induction p with
  | root hi => exact ⟨_, hi, ⟨.hole⟩⟩
  | snoc _ edge ih =>
    cases edge with
    | unit h => exact ih.child (.unit h)
    | left h =>
      obtain ⟨q⟩ := productive _
      exact ih.child (.left h q)
    | right h =>
      obtain ⟨q⟩ := productive _
      exact ih.child (.right h q)

def PolynomialBinaryRepresentatives (s : PosWord A →ₙ* S) : Prop :=
  ∃ c d : ℕ, ∀ {N : Type u} [Fintype N] (R : RuleTable N A)
    (hS : PositiveWordSubst R.raw.lang s) (T : ℕ), R.raw.HasShort T →
    repThickness (wordSubst_extendTyping hS) ≤ c * (R.presentationSize + T + 2)^d

theorem FibreCondition.polynomial_binary_representatives [DecidableEq S] [Nonempty S]
    {K : MinimalIdeal S} {s : PosWord A →ₙ* S}
    (hF : FibreCondition K s) (onto : Function.Surjective s) :
    PolynomialBinaryRepresentatives s := by
  classical
  obtain ⟨c, d, hbound⟩ := polynomial_representatives K s onto hF
  refine ⟨c, d, ?_⟩
  intro N _ R hS T hT
  apply repThickness_le (wordSubst_extendTyping hS)
  intro X
  let G := R.raw.retained
  letI : Fintype R.raw.Retained := Fintype.ofFinite _
  have hsub : PositiveWordSubst G.lang s := R.raw.retained_lang.symm ▸ hS
  obtain ⟨q⟩ := (R.raw.typed (extendTyping s)).retained_productive X
  let p := q.forgetRetained.eraseTypes
  let hr := X.property.2.eraseTypes
  let Y : R.raw.Retained := ⟨X.val.1, ⟨⟨p⟩, hr⟩⟩
  obtain ⟨r⟩ := R.raw.retained_trail Y
  have hreach : G.Reach Y := r.reach_of_productive R.raw.retained_productive
  obtain ⟨w, hw, hty, hdist⟩ :=
    hbound G hsub T (hasShort_retained hT) (p.retain hr) hreach
  have hy : (p.retain hr).yield = q.yield := by simp [p]
  rw [hy] at hty
  rw [hy, show G.lang = R.raw.lang from R.raw.retained_lang] at hdist
  refine ⟨ofList w, ⟨hty.trans (refinement_yield_type q), ?_⟩, ?_⟩
  · intro v
    have hd := X.property.2.same_distribution (wordSubst_extendTyping hS)
      v.forgetRetained q.forgetRetained
    exact (by simpa using hd : WordDist R.raw.lang (ofList v.yield) (ofList q.yield)).trans hdist
  · have hc := (retained_table_counts R).1
    exact hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))

/-- The representative-thickness equivalence of Theorem B. The
lower family is nonempty, so allowing the empty language in the
upper-bound quantifier does not weaken this classification. -/
theorem fibreCondition_iff_polynomial_binary_representatives [DecidableEq S] [Nonempty S]
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s) :
    FibreCondition K s ↔ PolynomialBinaryRepresentatives s := by
  refine ⟨fun hf => FibreCondition.polynomial_binary_representatives hf onto, ?_⟩
  intro ⟨c, d, h⟩
  by_contra hf
  obtain ⟨N, fN, R, hS, T, _, hT, hlower⟩ :=
    LowerEvidenceWitness.not_F_binary_rep_obstruction K s onto hf c d
  letI := fN
  exact (not_lt_of_ge (h R hS T hT)) hlower

end P11.FixedTyping.NullableBinaryCFG
