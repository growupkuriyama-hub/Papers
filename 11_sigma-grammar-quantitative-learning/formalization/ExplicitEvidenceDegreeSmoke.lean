import P11.GeneralExplicitEvidenceDegree

namespace P11.FixedTyping.ExplicitEvidenceDegreeSmoke
open FreeMonoid BinaryCFG GeneralCFG

local instance {S : Type*} [Fintype S] : Fintype (WithOne S) :=
  inferInstanceAs (Fintype (Option S))

private theorem degree_two : manuscriptSentinelDegree 2 = 2878 := by
  unfold manuscriptSentinelDegree
  dsimp only
  rw [show 4*(2+2) = (2:ℕ)^4 by decide, Nat.clog_pow _ _ (by decide)]

example : 3*manuscriptSentinelDegree 2+4 = 8638 := by rw [degree_two]

example {S : Type*} [Fintype S] [Semigroup S] [DecidableEq S]
    (K : MinimalIdeal S) (t : PosWord Bool →ₙ* S) (onto : Function.Surjective t)
    (hF : FibreCondition K t) :
    ∃ c : ℕ, ∀ (G : GeneralCFG (Fin 5) Bool) (T : ℕ) (_ : G.lang.Nonempty)
      (hS : PositiveWordSubst G.lang t), G.HasShort T →
      NullableBinaryCFG.repThickness
        (wordSubst_extendTyping (G.binary_lang.symm ▸ hS : PositiveWordSubst G.binary.lang t)) ≤
      c*(G.normalizationBudget T)^(3*manuscriptSentinelDegree (Fintype.card S)+2) := by
  obtain ⟨c,h⟩ := representative_degree_from_general K t onto hF
  exact ⟨c,fun G T hL hS hT => h G T hL hS hT⟩

end P11.FixedTyping.ExplicitEvidenceDegreeSmoke
