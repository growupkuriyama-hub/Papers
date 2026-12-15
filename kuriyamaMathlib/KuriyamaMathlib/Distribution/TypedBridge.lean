import KuriyamaMathlib.Distribution.FreeMonoidBridge
import KuriyamaMathlib.Distribution.Calculus

/-! Exact typed interfaces between the list closure calculus and the
free-monoid/positive-semigroup formulation. No finiteness is needed. -/
namespace KuriyamaMathlib

open Foundation.FixedTyping

theorem exists_shared_context_iff {A : Type*} (L : Set (FreeMonoid A))
    (x y : FreeMonoid A) :
    (∃ l r, l * x * r ∈ L ∧ l * y * r ∈ L) ↔
    (frames (FreeMonoid.ofList ⁻¹' L) {x.toList} ∩
      frames (FreeMonoid.ofList ⁻¹' L) {y.toList}).Nonempty := by
  constructor
  · rintro ⟨l, r, h⟩
    exact ⟨(l.toList, r.toList), by
      simpa [frames, ← FreeMonoid.toList_mul, mul_assoc] using h⟩
  · rintro ⟨⟨l, r⟩, h⟩
    exact ⟨FreeMonoid.ofList l, FreeMonoid.ofList r, by
      simpa [frames, ← FreeMonoid.toList_mul, mul_assoc] using h⟩

/-- A singleton is in its own observed fibre. Equality of the closures
in that fibre is precisely equality of ordinary accepting frames. -/
theorem singleton_typedClosure_eq_iff {A M : Type*} (L : Set (Word A))
    (obs : Word A → M) (x y : Word A) (ht : obs x = obs y) :
    typedClosure L {x} obs (obs x) = typedClosure L {y} obs (obs y) ↔
      frames L {x} = frames L {y} := by
  have hx : ({x} : Set (Word A)) ⊆ fiber obs (obs x) := by simp [fiber]
  have hy : ({y} : Set (Word A)) ⊆ fiber obs (obs y) := by simp [fiber]
  constructor
  · intro h
    rw [← frames_typedClosure L {x} obs (obs x) hx, h,
      frames_typedClosure L {y} obs (obs y) hy]
  · intro h
    simp only [typedClosure, closure, h, ht]

/-- On lists, require equality of singleton typed closures only for pairs
of the same type that share an accepting frame. -/
def SingletonClosureSubst {A M : Type*} (L : Set (Word A)) (obs : Word A → M) : Prop :=
  ∀ {x y}, obs x = obs y →
    (frames L {x} ∩ frames L {y}).Nonempty →
    typedClosure L {x} obs (obs x) = typedClosure L {y} obs (obs y)

theorem wordSubst_iff_singletonClosureSubst {A M : Type*} [Monoid M]
    (L : Set (FreeMonoid A)) (s : FreeMonoid A →* M) :
    WordSubst L s ↔ SingletonClosureSubst (FreeMonoid.ofList ⁻¹' L)
      (fun w => s (FreeMonoid.ofList w)) := by
  constructor
  · intro h x y ht hc
    have hs := (exists_shared_context_iff L (FreeMonoid.ofList x)
      (FreeMonoid.ofList y)).mpr hc
    have hf := (wordDist_iff_singleton_frames L (FreeMonoid.ofList x)
      (FreeMonoid.ofList y)).mp (h ht hs)
    exact (singleton_typedClosure_eq_iff _ _ x y ht).mpr hf
  · intro h x y ht hc
    have hshare := (exists_shared_context_iff L x y).mp hc
    have ht' : s (FreeMonoid.ofList x.toList) = s (FreeMonoid.ofList y.toList) := by
      simpa using ht
    have hf := (singleton_typedClosure_eq_iff _ (fun w => s (FreeMonoid.ofList w))
      x.toList y.toList ht').mp (h ht' hshare)
    exact (wordDist_iff_singleton_frames L x y).mpr hf

/-- Evaluate list words in the fresh-identity extension of a positive typing. -/
noncomputable def listExtendedTyping {A S : Type*} [Semigroup S] (s : PosWord A →ₙ* S)
    (w : Word A) : WithOne S :=
  extendTyping s (FreeMonoid.ofList w)

@[simp] theorem listExtendedTyping_nil {A S : Type*} [Semigroup S]
    (s : PosWord A →ₙ* S) : listExtendedTyping s [] = 1 := by
  exact map_one (extendTyping s)

theorem listExtendedTyping_pos {A S : Type*} [Semigroup S]
    (s : PosWord A →ₙ* S) (x : PosWord A) :
    listExtendedTyping s x.val.toList = (s x : WithOne S) := by
  simp [listExtendedTyping, extendTyping_pos]

theorem listExtendedTyping_pos_ne_nil {A S : Type*} [Semigroup S]
    (s : PosWord A →ₙ* S) (x : PosWord A) :
    listExtendedTyping s x.val.toList ≠ listExtendedTyping s [] := by
  rw [listExtendedTyping_pos, listExtendedTyping_nil]
  exact WithOne.coe_ne_one

theorem positiveWordSubst_iff_singletonClosureSubst {A S : Type*} [Semigroup S]
    (L : Set (FreeMonoid A)) (s : PosWord A →ₙ* S) :
    PositiveWordSubst L s ↔
      SingletonClosureSubst (FreeMonoid.ofList ⁻¹' L) (listExtendedTyping s) := by
  rw [show listExtendedTyping s = (fun w => extendTyping s (FreeMonoid.ofList w)) from rfl,
    ← wordSubst_iff_singletonClosureSubst L (extendTyping s)]
  constructor
  · exact wordSubst_extendTyping
  · intro h x y ht hc
    apply h _ hc
    simpa only [extendTyping_pos] using congrArg (fun t : S => (t : WithOne S)) ht


/-- The list-based nonempty-word condition, for arbitrary (not necessarily
multiplicative) observations. The surrounding frame may still be empty. -/
def PositiveListClosureSubst {A M : Type*} (L : Set (Word A))
    (obs : Word A → M) : Prop :=
  ∀ {x y}, x ≠ [] → y ≠ [] → obs x = obs y →
    (frames L {x} ∩ frames L {y}).Nonempty →
    typedClosure L {x} obs (obs x) = typedClosure L {y} obs (obs y)

/-- An observation refinement preserves positive substitutability, even
though the typed closures produced by the two observations can differ. -/
theorem positiveListClosureSubst_of_refines {A M N : Type*} (L : Set (Word A))
    (coarse : Word A → M) (fine : Word A → N) (forget : N → M)
    (hforget : ∀ w, coarse w = forget (fine w))
    (h : PositiveListClosureSubst L coarse) : PositiveListClosureSubst L fine := by
  intro x y hx hy ht hc
  have ht' : coarse x = coarse y := by rw [hforget x, hforget y, ht]
  exact (singleton_typedClosure_eq_iff L fine x y ht).mpr
    ((singleton_typedClosure_eq_iff L coarse x y ht').mp (h hx hy ht' hc))

/-- Including empty words adds no comparison when their observation is
fresh. This is false in general for an arbitrary monoid observation. -/
theorem singletonClosureSubst_iff_positiveList_of_fresh {A M : Type*}
    (L : Set (Word A)) (obs : Word A → M)
    (hf : ∀ w, w ≠ [] → obs w ≠ obs []) :
    SingletonClosureSubst L obs ↔ PositiveListClosureSubst L obs := by
  constructor
  · intro h _ _ _ _ ht hc
    exact h ht hc
  · intro h x y ht hc
    by_cases hx : x = []
    · subst x
      by_cases hy : y = []
      · subst y
        rfl
      · exact (hf y hy ht.symm).elim
    · by_cases hy : y = []
      · subst y
        exact (hf x hx ht).elim
      · exact h hx hy ht hc

end KuriyamaMathlib
