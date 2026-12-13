import P11.WitnessedPeriods

/-! Algebra of canonical sentinel words. The original pure lengths
and both discarded remainders are kept explicitly. All relations here
are word-distribution equivalences, not semigroup cancellations. -/

namespace P11.FixedTyping

variable {W M : Type*} [Monoid W] [Monoid M] {L : Set W}
variable {a ω z : W}

theorem canonical_identities {d d₀ g : ℕ}
    (hcomm : WordDist L (ω*a^d) (a^d*ω)) (hmin : WordDist L (ω*a^g*ω) (ω*a^d₀))
    (hdvd : d ∣ d₀) :
    let z := ω*a^g
    WordDist L (z*a^d) (a^d*z) ∧ WordDist L (z*z) (a^d₀*z) := by
  have hpow : a^g*a^d = a^d*a^g := by rw [← pow_add,← pow_add,Nat.add_comm g d]
  constructor
  · have hh := hcomm.append_right (a^g)
    simpa only [mul_assoc,hpow] using hh
  · have hdup := hmin.append_right (a^g)
    have hc := (hcomm.power_commute_of_dvd hdvd).append_right (a^g)
    simpa only [mul_assoc] using hdup.trans hc

/-- Pull the multiples of d out of the two pure pieces. The two
remainders, each below d, stay literally in the exterior context. -/
theorem canonical_shift {d d₀ g b L₀ R₀ : ℕ} (hd : 0<d) (hd₀ : 0<d₀)
    (hdb : d₀=g+b) (hdiv : d ∣ d₀) (hR : g≤R₀)
    {l r : W} (hacc : l*(a^L₀*ω*a^R₀)*r ∈ L)
    (hcomm : WordDist L ((ω*a^g)*a^d) (a^d*(ω*a^g))) :
    let V := d*(L₀/d) + d*((R₀-g)/d) + d₀
    (L₀+b+R₀)-2*d < V ∧ V ≤ L₀+b+R₀ ∧ d₀≤V ∧ d ∣ V ∧
      (l*a^(L₀%d))*(a^(V-d₀)*(ω*a^g))*(a^((R₀-g)%d)*r) ∈ L := by
  let u := d*(L₀/d)
  let v := d*((R₀-g)/d)
  let z := ω*a^g
  have hmod₁ : L₀%d < d := Nat.mod_lt _ hd
  have hmod₂ : (R₀-g)%d < d := Nat.mod_lt _ hd
  have hlen₁ : L₀%d+u = L₀ := Nat.mod_add_div L₀ d
  have hlen₂ : g+v+(R₀-g)%d = R₀ := by
    have he : (R₀-g)%d+v = R₀-g := Nat.mod_add_div (R₀-g) d
    omega
  change (L₀+b+R₀)-2*d < u+v+d₀ ∧ u+v+d₀ ≤ L₀+b+R₀ ∧ d₀≤u+v+d₀ ∧
    d ∣ u+v+d₀ ∧ (l*a^(L₀%d))*(a^(u+v+d₀-d₀)*z)*(a^((R₀-g)%d)*r) ∈ L
  refine ⟨by omega,by omega,by omega,Nat.dvd_add (Nat.dvd_add (dvd_mul_right d _) (dvd_mul_right d _)) hdiv,?_⟩
  let l' := l*a^(L₀%d)
  let r' := a^((R₀-g)%d)*r
  have hshape : a^L₀*ω*a^R₀ =
      a^(L₀%d)*(a^u*(z*a^v))*a^((R₀-g)%d) := by
    conv_lhs => rw [← hlen₁,← hlen₂]
    simp only [z,pow_add,mul_assoc]
  have hfirst : l'*(a^u*(z*a^v))*r' ∈ L := by
    rw [hshape] at hacc
    simpa only [l',r',mul_assoc] using hacc
  have ht := (hcomm.power_commute_of_dvd (dvd_mul_right d ((R₀-g)/d))).append_left (a^u)
  have hf := (ht l' r').mp hfirst
  simpa only [l',r',← mul_assoc (a^u),← pow_add,Nat.add_sub_cancel] using hf

private theorem clipped_difference {u v d₀ : ℕ} (hu : d₀≤u) (hv : d₀≤v) :
    max (u-d₀) (v-d₀) - min (u-d₀) (v-d₀) = max u v - min u v := by
  rcases le_total u v with h | h
  · rw [max_eq_right h,min_eq_left h, max_eq_right (Nat.sub_le_sub_right h _),
      min_eq_left (Nat.sub_le_sub_right h _)]
    omega
  · rw [max_eq_left h,min_eq_right h, max_eq_left (Nat.sub_le_sub_right h _),
      min_eq_right (Nat.sub_le_sub_right h _)]
    omega

/-- On the allowed multiples of d, acceptance in the shifted fixed
context is either a singleton or a residue class modulo lcm(d,p).
The divisibility statement uses an absolute difference to avoid
signed exponents. In the periodic case a positive pure word can
be shortened with the *same* derived letter period. -/
theorem canonical_acceptance_test {s : W →* M} (hL : WordSubst L s)
    (hleft : s a*s z=s z) (he : s a*s a=s a)
    {l r : W} {d d₀ V : ℕ} (hV : d₀≤V) (hdivV : d ∣ V)
    (hacc : l*(a^(V-d₀)*z)*r ∈ L) :
    (∀ u, d₀≤u → d ∣ u → (l*(a^(u-d₀)*z)*r ∈ L ↔ u=V)) ∨
      ∃ p>0, WordDist L a (a^(1+p)) ∧
        ∀ u, d₀≤u → d ∣ u →
          (l*(a^(u-d₀)*z)*r ∈ L ↔ Nat.lcm d p ∣ max V u - min V u) := by
  have hw : ∃ l' r', l'*z*r' ∈ L := ⟨l*a^(V-d₀),r,by simpa only [mul_assoc] using hacc⟩
  rcases period_set hL hleft hw with hsingle | ⟨p,hp,hperiod⟩
  · refine Or.inl (fun u hu _ => ?_)
    rw [accepted_iff_period hL hleft (V-d₀) (u-d₀) hacc,clipped_difference hV hu,hsingle]
    omega
  · have hpa : IsPeriod L a z p := (hperiod p).mpr dvd_rfl
    refine Or.inr ⟨p,hp,letter_period_of_word_period hL he hp hpa hw,?_⟩
    intro u hu hdivu
    have hd : d ∣ max V u - min V u := by
      rcases le_total V u with h | h
      · rw [max_eq_right h,min_eq_left h]
        exact Nat.dvd_sub hdivu hdivV
      · rw [max_eq_left h,min_eq_right h]
        exact Nat.dvd_sub hdivV hdivu
    rw [accepted_iff_period hL hleft (V-d₀) (u-d₀) hacc,clipped_difference hV hu,hperiod,
      Nat.lcm_dvd_iff]
    simp only [hd,true_and]

/-- If a positive letter period is known, every positive pure word
has a positive representative of length at most the period. -/
theorem shorten_pure_power {p n : ℕ} (hp : 0<p) (hn : 0<n)
    (h : WordDist L a (a^(1+p))) :
    ∃ j, 0<j ∧ j≤p ∧ WordDist L (a^n) (a^j) := by
  let r := (n-1)%p
  let k := (n-1)/p
  have hsum : r+p*k = n-1 := Nat.mod_add_div (n-1) p
  have hr : r<p := Nat.mod_lt _ hp
  have hmul (m : ℕ) : WordDist L a (a^(1+p*m)) := by
    induction m with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero,pow_one] using WordDist.refl (L:=L) a
    | succ m ih =>
      have ha := h.append_right (a^(p*m))
      have hb : a*a^(p*m) = a^(1+p*m) := by rw [pow_add,pow_one]
      rw [hb,← pow_add] at ha
      rw [Nat.mul_succ,show 1+(p*m+p)=(1+p)+p*m by omega]
      exact ih.trans ha
  refine ⟨r+1,Nat.succ_pos r,by omega,?_⟩
  have hw := (hmul k).append_right (a^r)
  have ha : a*a^r = a^(r+1) := (pow_succ' _ _).symm
  rw [ha,← pow_add,show 1+p*k+r=n by omega] at hw
  exact hw.symm

end P11.FixedTyping
