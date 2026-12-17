import P11.LocalPeriodExchange

/-! Algebra of the distance codes after the original derivation has
supplied matching accepting contexts. Types are only used for
witnessed substitution. Distributional equivalence is never cancelled. -/

namespace P11.FixedTyping.LocalPeriod

variable {W M : Type*} [Monoid W] [Monoid M]
variable {L : Set W} {s : W →* M} {a psi : W}

abbrev CommonContext (L : Set W) (x y : W) : Prop := ∃ l r, l*x*r ∈ L ∧ l*y*r ∈ L

private theorem image_left (h : s a * s psi = s psi) (k : ℕ) :
    s (a^k*psi) = s psi := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,map_mul,ih,h]

private theorem image_right (h : s psi * s a = s psi) (k : ℕ) :
    s (psi*a^k) = s psi := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,map_mul,ih,h]

/-- One common context for the left and right installation gives
commutation at that distance. Padding by a power preserves it. -/
theorem padded_commutation (hL : WordSubst L s)
    (hleft : s a*s psi=s psi) (hright : s psi*s a=s psi)
    {d : ℕ} (h : CommonContext L (psi*a^d) (a^d*psi)) (g : ℕ) :
    WordDist L ((psi*a^g)*a^d) (a^d*(psi*a^g)) := by
  have hd := hL ((image_right hright d).trans (image_left hleft d).symm) h
  have hpow : a^g*a^d=a^d*a^g := by rw [← pow_add,← pow_add,Nat.add_comm]
  rw [mul_assoc psi,hpow,← mul_assoc psi]
  simpa only [mul_assoc] using hd.append_right (a^g)

/-- The common-context witness from applying one or both sites at
the least distance yields the collapse identity for the padded word. -/
theorem padded_collapse (hL : WordSubst L s) (hright : s psi*s a=s psi)
    (hidem : s psi*s psi=s psi) (g D : ℕ)
    (happly : CommonContext L (psi*a^g*psi) (psi*a^D))
    (hcomm : WordDist L ((psi*a^g)*a^D) (a^D*(psi*a^g))) :
    WordDist L ((psi*a^g)*(psi*a^g)) (a^D*(psi*a^g)) := by
  have hitype : s (psi*a^g*psi)=s (psi*a^D) := by
    rw [map_mul s (psi*a^g) psi,image_right hright g,hidem,image_right hright D]
  have hn := (hL hitype happly).append_right (a^g)
  have hf : (psi*a^D)*a^g=(psi*a^g)*a^D := by
    rw [mul_assoc psi,mul_assoc psi,← pow_add,← pow_add,Nat.add_comm]
  rw [hf] at hn
  exact ((by simpa only [mul_assoc] using hn) :
    WordDist L ((psi*a^g)*(psi*a^g)) ((psi*a^g)*a^D)).trans hcomm

/-- The neutral return preserves the literal factor type. One
witnessed substitution and right padding then give a distance code. -/
theorem code_of_neutral_return (hL : WordSubst L s) (hright : s psi*s a=s psi)
    {short : W} {d g : ℕ} (hσ : s short=s psi)
    (hc : CommonContext L short (psi*a^d))
    (hcomm : WordDist L ((psi*a^g)*a^d) (a^d*(psi*a^g))) :
    WordDist L (short*a^g) (a^d*(psi*a^g)) := by
  have htype := hσ.trans (image_right hright d).symm
  have hn := (hL htype hc).append_right (a^g)
  have hf : (psi*a^d)*a^g=(psi*a^g)*a^d := by
    rw [mul_assoc psi,mul_assoc psi,← pow_add,← pow_add,Nat.add_comm]
  rw [hf] at hn
  exact hn.trans hcomm

end P11.FixedTyping.LocalPeriod
