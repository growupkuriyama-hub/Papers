import P11.WitnessedPeriods
import Mathlib.Data.List.Induction

/-! Distributional identities for the arbitrary-cut local-period proof.
Common-context deductions move the suffix and the shorter power into
the witnessing context; they never cancel a type in the finite monoid. -/

namespace P11.FixedTyping.LocalPeriod

variable {W M : Type*} [Monoid W] [Monoid M]
variable {L : Set W} {s : W →* M} {a z : W}

private theorem image_pos_pow (he : s a * s a = s a) (n : ℕ) :
    s (a^(n+1)) = s a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a (n+1), map_mul, ih, he]

/-- The initial test of Appendix C for the positive-word substitution
interface. Both powers must be positive; no condition on the suffix type
is used. -/
theorem power_test_of_positive_context
    (subst : ∀ {x y : W}, x ≠ 1 → y ≠ 1 → s x = s y →
      (∃ l r, l*x*r ∈ L ∧ l*y*r ∈ L) → WordDist L x y)
    (he : s a * s a = s a) (ha : a ≠ 1)
    {i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    (hb : a^(1+(j-i)) ≠ 1) {l r : W}
    (hx : l*(a^i*z)*r ∈ L) (hy : l*(a^j*z)*r ∈ L) :
    WordDist L a (a^(1+(j-i))) := by
  apply subst ha hb
  · rw [Nat.add_comm 1, image_pos_pow he]
  · have hpow₁ : a^(i-1)*a = a^i := by
      rw [← pow_succ, show i-1+1=i by omega]
    have hpow₂ : a^(i-1)*a^(1+(j-i)) = a^j := by
      rw [← pow_add, show i-1+(1+(j-i))=j by omega]
    refine ⟨l*a^(i-1), z*r, ?_, ?_⟩
    · rw [show (l*a^(i-1))*a*(z*r) = l*((a^(i-1)*a)*z)*r by simp only [mul_assoc], hpow₁]
      exact hx
    · rw [show (l*a^(i-1))*a^(1+(j-i))*(z*r) = l*((a^(i-1)*a^(1+(j-i)))*z)*r by
        simp only [mul_assoc], hpow₂]
      exact hy

/-- One code can be added to the right without assuming commutation
with every power of the base. Only the new code's distance is needed. -/
theorem add_code {p d D : ℕ}
    (hcomm : WordDist L (z*a^d) (a^d*z))
    (hcollapse : WordDist L (z*z) (a^D*z)) :
    WordDist L ((a^p*z)*(a^d*z)) (a^(p+d+D)*z) := by
  have h₁ : WordDist L ((a^p*z)*(a^d*z)) ((a^p*a^d)*(z*z)) := by
    simpa only [mul_assoc] using (hcomm.append_left (a^p)).append_right z
  have h₂ := hcollapse.append_left (a^p*a^d)
  exact h₁.trans (by simpa only [← mul_assoc, ← pow_add] using h₂)

/-- The exponent of a nonempty list of codes is exactly the sum of
their values minus the offset D, independent of order. -/
theorem codes_have_total (D : ℕ)
    (hcollapse : WordDist L (z*z) (a^D*z)) (xs : List (ℕ × W)) (hn : xs ≠ [])
    (hxs : ∀ c ∈ xs, WordDist L c.2 (a^c.1*z) ∧ WordDist L (z*a^c.1) (a^c.1*z)) :
    ∃ n : ℕ, n+D = (xs.map (fun c => c.1+D)).sum ∧
      WordDist L (xs.map Prod.snd).prod (a^n*z) := by
  induction xs using List.reverseRecOn with
  | nil => exact (hn rfl).elim
  | append_singleton xs c ih =>
    have hc := hxs c (by simp)
    by_cases hx : xs = []
    · subst xs
      exact ⟨c.1,by simp,by simpa using hc.1⟩
    · obtain ⟨n,hn,hg⟩ := ih hx (fun d hd => hxs d (List.mem_append_left _ hd))
      refine ⟨n+c.1+D,?_,?_⟩
      · simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
          List.sum_nil,Nat.add_zero,← hn]
        omega
      · simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
          List.prod_nil,mul_one]
        exact ((hg.append_right c.2).trans (hc.1.append_left _)).trans (add_code hc.2 hcollapse)

end P11.FixedTyping.LocalPeriod
