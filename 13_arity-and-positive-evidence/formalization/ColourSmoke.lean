import P13.Colour
import P13.OneHoleGrowth

open P13 P11.FixedTyping

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def typing : PosWord Bool →ₙ* Unit where
  toFun _ := ()
  map_mul' _ _ := rfl

private def w := [true,false,true,false,true]

example : ∃ D : LoopCut Bool, D.anchor.val.length=1 ∧
    D.z 1=FreeMonoid.ofList w ∧ D.Agrees typing :=
  exists_loop_cut typing w (by decide)

example {A S : Type*} [Semigroup S] (C : P13.Observation.Tests S)
    (t : PosWord A →ₙ* S) (h : ¬P13.Observation.RestrictedFibreCondition C t) :
    ∃ (e : S) (f : (Fin 3 → Bool) → PosWord A), Function.Injective f ∧
      e ∉ P13.Observation.safeIdeal C ∧ ∀ a, t (f a)=e := by
  obtain ⟨e,_,he,d,_,hE⟩ := P13.Observation.exponential_outside_safe t h
  obtain ⟨f,hf,hval⟩ := hE 3 (by decide)
  exact ⟨e,f,hf,he,fun a => (hval a).2⟩
