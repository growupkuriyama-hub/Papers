import P13.ExchangeCrossing
import P13.ExchangeIncidence

open P13 P13.OneHole P11.FixedTyping

private def a : Word Char := FreeMonoid.of 'a'

private theorem leads (n : ℕ) : ∃ w : Word Char, a^(n+1)=a*w :=
  ⟨a^n,pow_succ' _ _⟩

-- Different length pieces are rewritten one at a time, using the
-- guard at the start of the next piece. The final guard stays put.
example (L : Set (Word Char)) :
    WordDist L (a^1*a^2*a^3*a^4*a) (a^10*a) := by
  exact guarded_four (L:=L) (z:=a) (a:=a) (u₁:=a^1) (u₂:=a^2) (u₃:=a^3) (u₄:=a^4)
    (k₁:=1) (k₂:=2) (k₃:=3) (k₄:=4) (leads 0) (leads 1) (leads 2) (leads 3)
    (.refl _) (.refl _) (.refl _) (.refl _)

private def allTriples := (Finset.univ : Finset (Fin 4)).powersetCard 3

example : (4 : ℕ).choose 3≤allTriples.card*(3 : ℕ).choose 3 := by
  apply active_triple_count (n:=4) (r:=3) (by decide) (by decide) allTriples
  · intro t ht; exact (Finset.mem_powersetCard.mp ht).2
  · intro F hF
    exact ⟨F,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hF⟩,by rfl⟩
