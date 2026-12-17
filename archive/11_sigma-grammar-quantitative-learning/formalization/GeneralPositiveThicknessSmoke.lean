import P11.NormalizedSliceDegree
import P11.WordEvidenceDegree
import Mathlib.Tactic.FinCases

namespace P11.FixedTyping.GeneralPositiveThicknessSmoke

open GeneralCFG FreeMonoid NullableBinaryCFG

-- All old nonterminals have an empty yield. The only nonempty
-- derivation starts by crossing the unit cycle to its exit.
private def G : GeneralCFG (Fin 3) Bool where
  initial := {0}
  rules := {(0,[.inr 1,.inr 2,.inr 2]), (1,[.inr 0]), (1,[.inl true]),
    (1,[]), (2,[])}

private theorem p₁ : G.Parse [.inr 1] [] :=
  .step (by decide : (1,[]) ∈ G.rules) .nil .nil

private theorem p₂ : G.Parse [.inr 2] [] :=
  .step (by decide : (2,[]) ∈ G.rules) .nil .nil

private theorem p₀ : G.Parse [.inr 0] [] :=
  .step (by decide : (0,[.inr 1,.inr 2,.inr 2]) ∈ G.rules)
    (p₁.append (p₂.append p₂)) .nil

private theorem nonempty0 : G.Parse [.inr 0] [true] :=
  .step (by decide : (0,[.inr 1,.inr 2,.inr 2]) ∈ G.rules)
    ((GeneralCFG.Parse.step (by decide : (1,[.inl true]) ∈ G.rules)
      (.letter .nil) .nil).append (p₂.append p₂)) .nil

private theorem zero_thickness : G.HasShort 0 := by
  intro X w p
  refine ⟨[], ?_, by decide⟩
  fin_cases X
  · exact p₀
  · exact p₁
  · exact p₂

example : ∃ v, G.Parse [.inr 0] v ∧ v ≠ [] ∧ v.length ≤ G.presentationSize :=
  by simpa using short_nonempty zero_thickness nonempty0 (by decide)

example : ofList [true] ∈ G.binary.retained.positive.lang := by
  rw [G.retained_positive_lang]
  exact ⟨⟨0,by decide,_,nonempty0,rfl⟩,by intro h; cases congrArg FreeMonoid.toList h⟩

example : (1 : FreeMonoid Bool) ∉ G.binary.retained.positive.lang := by
  rw [G.retained_positive_lang]
  simp

example : G.binary.retained.positive.HasShort (2*G.presentationSize) := by
  have hl : G.lang.Nonempty := ⟨1,0,by decide,[],p₀,rfl⟩
  intro X p
  simpa using G.retained_positive_hasShort hl zero_thickness p

end P11.FixedTyping.GeneralPositiveThicknessSmoke
