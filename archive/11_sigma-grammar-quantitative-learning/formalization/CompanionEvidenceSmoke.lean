import P11.CompanionEvidence

namespace P11.FixedTyping.Companion.Smoke

open FreeMonoid NullableBinaryCFG DirectWordRec

local instance : Semigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc

private def t : PosWord Bool →ₙ* Bool where
  toFun _ := true
  map_mul' _ _ := rfl

private def D : Finset (List Bool) := {[false,false],[false,true]}

private def x : Name D :=
  ⟨⟨[false],factors_spec.mpr ⟨[false],[],by simp [D]⟩⟩,by decide⟩
private def y : Name D :=
  ⟨⟨[true],factors_spec.mpr ⟨[false],[],by simp [D]⟩⟩,by decide⟩
private def xx : Name D :=
  ⟨⟨[false,false],factors_spec.mpr ⟨[],[],by simp [D]⟩⟩,by decide⟩

private theorem same_context : linked t D x y :=
  ⟨rfl,[false],[],by simp [D,x],by simp [D,y]⟩

-- Binaries see raw spellings, but the U rule can change the yield of
-- a factor. This output is genuinely new relative to the two data.
example : ofList [true,false] ∈ (recGrammar t D).lang := by
  refine ⟨none,Set.mem_singleton _,?_,?_⟩
  · refine .unit (Y := some xx) (show [false,false] ∈ D by simp [D])
      (.fork (Y := some x) (Z := some x) rfl
        (.unit (Y := some y) same_context (.leaf (a := true) rfl))
        (.leaf (a := false) rfl))
  · rfl

example : ofList [true,false] ∉ data D := by simp [data,D]

-- Positive words here have the same old identity type. That type
-- cannot make epsilon available without an actual empty datum.
example : (1 : FreeMonoid Bool) ∉ (recGrammar t D).lang := by
  rw [companion_epsilon_iff]
  simp [D]

example : (1 : FreeMonoid Bool) ∈ (recGrammar t {[]}).lang :=
  (companion_epsilon_iff t {[]}).mpr (by simp)

end P11.FixedTyping.Companion.Smoke
