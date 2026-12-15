import KuriyamaMathlib.Distribution.Closure
import KuriyamaMathlib.Foundation.PositiveTyping

/-! Relate the legacy list-based frames to the free-monoid word distribution.
This bridge concerns untyped one-hole distributions; it does not conflate
positive-semigroup typing with finite-monoid typing. -/
namespace KuriyamaMathlib

open Foundation.FixedTyping

/-- Two free-monoid words have the same distribution exactly when their
singleton kernels have the same frames in the language viewed as lists. -/
theorem wordDist_iff_singleton_frames {A : Type*} (L : Set (FreeMonoid A))
    (x y : FreeMonoid A) :
    WordDist L x y ↔
      frames (FreeMonoid.ofList ⁻¹' L) {x.toList} =
      frames (FreeMonoid.ofList ⁻¹' L) {y.toList} := by
  constructor
  · intro h
    ext c
    rcases c with ⟨l, r⟩
    simpa [frames, ← FreeMonoid.toList_mul, mul_assoc] using
      h (FreeMonoid.ofList l) (FreeMonoid.ofList r)
  · intro h l r
    have he := Set.ext_iff.mp h (l.toList, r.toList)
    simpa [frames, ← FreeMonoid.toList_mul, mul_assoc] using he

end KuriyamaMathlib
