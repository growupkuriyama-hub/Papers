import KuriyamaMathlib.Distribution.TypedBridge

/-! Mirrors of the source-pinned Paper 02 CFG and TCS #1 definitions.
This module does not import the historical Lean package. -/
namespace KuriyamaMathlib.LegacyCFG

def Distribution {A : Type*} (L : Set (Word A)) (x : Word A) : Set (Word A × Word A) :=
  {c | c.1 ++ x ++ c.2 ∈ L}

def HaveSharedContext {A : Type*} (L : Set (Word A)) (x y : Word A) : Prop :=
  ∃ l r : Word A, l ++ x ++ r ∈ L ∧ l ++ y ++ r ∈ L

/-- Only the two substituted words must be nonempty. -/
def ObservationSubstitutable {A M : Type*} (obs : Word A → M) (L : Set (Word A)) : Prop :=
  ∀ x y : Word A, x ≠ [] → y ≠ [] → obs x = obs y →
    HaveSharedContext L x y → Distribution L x = Distribution L y

theorem distribution_eq_frames {A : Type*} (L : Set (Word A)) (x : Word A) :
    Distribution L x = frames L {x} := by
  ext c
  simp [Distribution, frames]

theorem shared_iff_frames_nonempty {A : Type*} (L : Set (Word A)) (x y : Word A) :
    HaveSharedContext L x y ↔ (frames L {x} ∩ frames L {y}).Nonempty := by
  constructor
  · rintro ⟨l, r, hc⟩
    exact ⟨(l, r), by simpa [frames] using hc⟩
  · rintro ⟨⟨l, r⟩, hc⟩
    exact ⟨l, r, by simpa [frames] using hc⟩

theorem observationSubstitutable_iff_positiveListClosure {A M : Type*}
    (L : Set (Word A)) (obs : Word A → M) :
    ObservationSubstitutable obs L ↔ PositiveListClosureSubst L obs := by
  constructor
  · intro h x y hx hy ht hc
    have hd := h x y hx hy ht ((shared_iff_frames_nonempty L x y).mpr hc)
    rw [distribution_eq_frames, distribution_eq_frames] at hd
    exact (singleton_typedClosure_eq_iff L obs x y ht).mpr hd
  · intro h x y hx hy ht hc
    rw [distribution_eq_frames, distribution_eq_frames]
    exact (singleton_typedClosure_eq_iff L obs x y ht).mp
      (h hx hy ht ((shared_iff_frames_nonempty L x y).mp hc))

/-- Refinement needs no globally defined factor map. -/
theorem observationSubstitutable_of_sameFibre {A M N : Type*}
    {L : Set (Word A)} {coarse : Word A → M} {fine : Word A → N}
    (href : ∀ {x y}, x ≠ [] → y ≠ [] → fine x = fine y → coarse x = coarse y)
    (h : ObservationSubstitutable coarse L) : ObservationSubstitutable fine L := by
  intro x y hx hy ht hc
  exact h x y hx hy (href hx hy ht) hc

end KuriyamaMathlib.LegacyCFG
