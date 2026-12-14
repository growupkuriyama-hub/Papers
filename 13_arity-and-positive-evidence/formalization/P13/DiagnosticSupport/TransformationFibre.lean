import P13.DiagnosticSupport.LabelledPairBranch

/-! From finite semigroup typing to the concrete state-pair test.
The action is faithful and composed in word-reading order. -/

namespace P11.FixedTyping

open LabelledGraph

variable {A Q S : Type*} [Semigroup S]

/-- A faithful action into transformations of Q, with products read
left to right as in the manuscript. -/
structure ReadingAction (S Q : Type*) [Semigroup S] where
  act : S → Q → Q
  act_mul : ∀ x y q, act (x * y) q = act y (act x q)
  faithful : Function.Injective act

namespace ReadingAction

variable (T : ReadingAction S Q)

def step (s : PosWord A →ₙ* S) (q : Q) (a : A) : Q := T.act (s (letter a)) q

theorem read_positive (s : PosWord A →ₙ* S) (p : Q) (w : PosWord A) :
    read (T.step s) p w.val.toList = T.act (s w) p := by
  suffices aux : ∀ (xs : List A) (p : Q) (w : PosWord A), w.val.toList = xs →
      read (T.step s) p xs = T.act (s w) p by
    exact aux _ p w rfl
  intro xs
  induction xs with
  | nil =>
    intro p w h
    exact (w.property (FreeMonoid.toList.injective h)).elim
  | cons a xs ih =>
    intro p w h
    cases hxs : xs with
    | nil =>
      have hw : w = letter a := Subtype.ext (FreeMonoid.toList.injective (h.trans (by simp [hxs])))
      subst w
      rfl
    | cons b bs =>
      let v : PosWord A := ⟨FreeMonoid.ofList (b :: bs), by
        intro hnil
        cases congrArg FreeMonoid.toList hnil⟩
      have hw : w = letter a * v := Subtype.ext (FreeMonoid.toList.injective (h.trans (by
        simp [FreeMonoid.toList_mul, hxs, v])))
      have hread := ih (T.step s p a) v hxs.symm
      rw [hxs] at hread
      rw [read_cons, hread, hw, map_mul, T.act_mul]
      rfl

/-- An idempotent type is transient exactly when it fixes two distinct
states that can be identified by some (positive) type. -/
theorem transient_iff_fixed_merge [Finite S] (K : MinimalIdeal S) {e : S}
    (he : e * e = e) :
    e ∉ K.carrier ↔ ∃ p q : Q, p ≠ q ∧ T.act e p = p ∧ T.act e q = q ∧
      ∃ z : S, T.act z p = T.act z q := by
  classical
  refine ⟨?_, ?_⟩
  · intro ht
    obtain ⟨f, _, hff, hne, hef, hfe⟩ := K.exists_proper_idempotent he ht
    have hd : ∃ v : Q, T.act e v ≠ T.act f v := by
      by_contra h
      push_neg at h
      exact hne (T.faithful (funext h).symm)
    obtain ⟨v, hv⟩ := hd
    refine ⟨T.act e v, T.act f v, hv, ?_, ?_, f, ?_⟩
    · rw [← T.act_mul, he]
    · rw [← T.act_mul, hfe]
    · rw [← T.act_mul, ← T.act_mul, hef, hff]
  · rintro ⟨p, q, hne, hp, hq, z, hm⟩ hk
    letI := Corner.monoid e he
    let x := Corner.sandwich he z
    have hmerge : T.act x.val p = T.act x.val q := by
      simp only [x, Corner.val_sandwich, T.act_mul, hp, hq, hm]
    obtain ⟨u, hu⟩ := K.isUnit_corner he hk x
    have hi : x * (↑u⁻¹ : Corner e) = 1 := by rw [← hu, Units.mul_inv]
    have hback (v : Q) : T.act (↑u⁻¹ : Corner e).val (T.act x.val v) = T.act e v := by
      rw [← T.act_mul, ← Corner.val_mul he, hi, Corner.val_one he]
    exact hne (hp.symm.trans ((hback p).symm.trans
      ((congrArg (T.act (↑u⁻¹ : Corner e).val) hmerge).trans ((hback q).trans hq))))

/-- Failure of (F) forces the mergeable equal-length return witness
in the supplied transition graph. -/
theorem not_fibreCondition_implies_pair_returns [Finite S] (K : MinimalIdeal S)
    (s : PosWord A →ₙ* S) (onto : Function.Surjective s) (hn : ¬ FibreCondition K s) :
    ∃ p, Mergeable (T.step s) p ∧ DistinctEqualLengthReturns (pairStep (T.step s)) p := by
  classical
  unfold FibreCondition CommFibre at hn
  push_neg at hn
  obtain ⟨e, he, ht, x, y, hx, hy, hxy⟩ := hn
  obtain ⟨p, q, hne, hp, hq, z, hz⟩ := (T.transient_iff_fixed_merge K he).mp ht
  obtain ⟨w, hw⟩ := onto z
  have hpq : read (pairStep (T.step s)) (p, q) w.val.toList = (T.act z p, T.act z p) := by
    rw [read_pairStep, T.read_positive, T.read_positive, hw, hz]
  refine ⟨(p, q), ⟨hne, T.act z p, w.val.toList, hpq⟩, (x*y).val.toList, (y*x).val.toList,
    fun h => hxy (FreeMonoid.toList.injective h), ?_, ?_, ?_⟩
  · simp only [PosWord.val_mul, FreeMonoid.toList_mul, List.length_append, Nat.add_comm]
  · rw [read_pairStep, T.read_positive, T.read_positive, map_mul, hx, hy, he, hp, hq]
  · rw [read_pairStep, T.read_positive, T.read_positive, map_mul, hx, hy, he, hp, hq]

end ReadingAction

end P11.FixedTyping
