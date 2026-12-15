import KuriyamaMathlib.Foundation.FibreWords
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Find

/-! Distributional identities in the canonical-word step of the
many-sentinel proof. The arguments move a common prefix into an
accepting context, never cancel in the observer monoid. -/

namespace KuriyamaMathlib.Foundation.FixedTyping

variable {W M : Type*} [Monoid W] [Monoid M]

def WordDist (L : Set W) (x y : W) : Prop :=
  ∀ l r, l*x*r ∈ L ↔ l*y*r ∈ L

def WordSubst (L : Set W) (s : W →* M) : Prop :=
  ∀ {x y}, s x = s y → (∃ l r, l*x*r ∈ L ∧ l*y*r ∈ L) → WordDist L x y

namespace WordDist

variable {L : Set W} {x y z : W}

theorem refl (x : W) : WordDist L x x := fun _ _ => Iff.rfl

theorem symm (h : WordDist L x y) : WordDist L y x := fun l r => (h l r).symm

theorem trans (h : WordDist L x y) (h' : WordDist L y z) : WordDist L x z :=
  fun l r => (h l r).trans (h' l r)

theorem append_left (h : WordDist L x y) (a : W) : WordDist L (a*x) (a*y) := by
  intro l r
  simpa only [mul_assoc] using h (l*a) r

theorem append_right (h : WordDist L x y) (a : W) : WordDist L (x*a) (y*a) := by
  intro l r
  simpa only [mul_assoc] using h l (a*r)

theorem power_commute {a z : W} (h : WordDist L (z*a) (a*z)) (n : ℕ) :
    WordDist L (z*a^n) (a^n*z) := by
  induction n with
  | zero => simpa only [pow_zero, mul_one, one_mul] using (refl (L := L) z)
  | succ n ih =>
    rw [pow_succ, ← mul_assoc z]
    exact (ih.append_right a).trans (by
      simpa only [mul_assoc] using h.append_left (a^n))

theorem power_commute_of_dvd {a z : W} {d n : ℕ}
    (h : WordDist L (z*a^d) (a^d*z)) (hn : d ∣ n) :
    WordDist L (z*a^n) (a^n*z) := by
  obtain ⟨m,rfl⟩ := hn
  simpa only [pow_mul] using h.power_commute m

/-- A pure gap in the correct residue class collapses to a
single sentinel after replacing the minimum gap. -/
theorem pure_gap_collapse {a omega : W} {g d d₀ : ℕ}
    (h : WordDist L (omega*a^d) (a^d*omega))
    (hmin : WordDist L (omega*a^g*omega) (omega*a^d₀))
    (hd₀ : d ∣ d₀) (x : ℕ) (hx : g ≤ x) (hdx : d ∣ x-g) :
    WordDist L (omega*a^x*omega) (a^(x-g+d₀)*omega) := by
  have hd := h.power_commute_of_dvd hdx
  have hd' := h.power_commute_of_dvd hd₀
  have h1 : WordDist L (omega*a^x*omega) (a^(x-g)*(omega*a^g*omega)) := by
    have hp : a^(x-g)*a^g = a^x := by
      rw [← pow_add, Nat.sub_add_cancel hx]
    have hh := (hd.append_right (a^g)).append_right omega
    simpa only [mul_assoc, hp] using hh
  exact h1.trans ((hmin.append_left (a^(x-g))).trans (by
    simpa only [← mul_assoc, ← pow_add] using hd'.append_left (a^(x-g))))

end WordDist

section Difference

variable {L : Set W} {s : W →* M} {a z : W}

def WitnessedCommute (L : Set W) (a z : W) (d : ℕ) : Prop :=
  WordDist L (z*a^d) (a^d*z) ∧ ∃ l r, l*(z*a^d)*r ∈ L

private theorem mul_pow_absorbs {x y : M} (h : x*y=x) (n : ℕ) : x*y^n=x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, h]

private theorem pow_mul_absorbs {x y : M} (h : y*x=x) (n : ℕ) : y^n*x=x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, ih]

/-- The raw types of the two suffixes agree even when their shared
prefix has a noncancellative type. -/
theorem witnessedCommute_sub (hL : WordSubst L s)
    (hright : s z * s a = s z) (hleft : s a * s z = s z)
    {p q : ℕ} (hpq : p ≤ q)
    (hp : WitnessedCommute L a z p) (hq : WitnessedCommute L a z q) :
    WitnessedCommute L a z (q-p) := by
  obtain ⟨hdq,l,r,hq⟩ := hq
  have happ : a^p*a^(q-p) = a^q := by rw [← pow_add, Nat.add_sub_of_le hpq]
  have h₁ : l*(a^p*z*a^(q-p))*r ∈ L := by
    apply (hp.1.append_right (a^(q-p)) l r).mp
    rwa [mul_assoc z, happ]
  have h₂ : l*(a^p*(a^(q-p)*z))*r ∈ L := by
    rw [← mul_assoc (a^p), happ]
    exact (hdq l r).mp hq
  have hty : s (z*a^(q-p)) = s (a^(q-p)*z) := by
    simp only [map_mul, map_pow, mul_pow_absorbs hright, pow_mul_absorbs hleft]
  have h₁' : (l*a^p)*(z*a^(q-p))*r ∈ L := by simpa only [mul_assoc] using h₁
  have h₂' : (l*a^p)*(a^(q-p)*z)*r ∈ L := by simpa only [mul_assoc] using h₂
  exact ⟨hL hty ⟨_, _, h₁', h₂'⟩, _, _, h₁'⟩

/-- The Euclidean step can reduce all the way to the actual gcd.
The endpoint zero is allowed only after producing an accepting witness. -/
theorem witnessedCommute_gcd (hL : WordSubst L s)
    (hright : s z * s a = s z) (hleft : s a * s z = s z)
    (p q : ℕ) (hp : WitnessedCommute L a z p) (hq : WitnessedCommute L a z q) :
    WitnessedCommute L a z (Nat.gcd p q) := by
  generalize ht : p+q = n
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases he : p = q
    · subst q
      simpa only [Nat.gcd_self] using hp
    by_cases hz : p = 0
    · subst p
      simpa only [Nat.gcd_zero_left] using hq
    by_cases hz' : q = 0
    · subst q
      simpa only [Nat.gcd_zero_right] using hp
    rcases lt_or_gt_of_ne he with hlt | hlt
    · have hw := witnessedCommute_sub hL hright hleft hlt.le hp hq
      rw [← Nat.gcd_sub_self_right hlt.le]
      exact ih _ (by omega) _ _ hp hw rfl
    · have hw := witnessedCommute_sub hL hright hleft hlt.le hq hp
      rw [← Nat.gcd_sub_self_left hlt.le]
      exact ih _ (by omega) _ _ hw hq rfl

/-- Acceptance of two exponents in one context yields an intrinsic
period of the canonical word. This does not cancel raw types or
cancel a prefix inside distribution equivalence. -/
theorem period_of_common_context (hL : WordSubst L s) (hleft : s a * s z = s z)
    {i j : ℕ} (hij : i ≤ j) {l r : W}
    (hi : l*(a^i*z)*r ∈ L) (hj : l*(a^j*z)*r ∈ L) :
    WordDist L z (a^(j-i)*z) := by
  apply hL
  · simp only [map_mul, map_pow, pow_mul_absorbs hleft]
  · refine ⟨l*a^i, r, ?_, ?_⟩
    · simpa only [mul_assoc] using hi
    · rwa [mul_assoc l, ← mul_assoc (a^i), ← pow_add, Nat.add_sub_of_le hij]

/-- A positive period of the canonical word induces a same-type
period for all positive pure powers, via one witnessed substitution. -/
theorem letter_period_of_word_period (hL : WordSubst L s)
    (he : s a * s a = s a) {p : ℕ} (hp : 0 < p)
    (h : WordDist L z (a^p*z)) (hw : ∃ l r, l*z*r ∈ L) :
    WordDist L a (a^(1+p)) := by
  obtain ⟨l,r,hw⟩ := hw
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h1 := (h l r).mp hw
  have h2 := (h.append_left (a^(t+1)) l r).mp h1
  have hx : (a^t)*a = a^(t+1) := (pow_succ _ _).symm
  have hy : (a^t)*a^(1+(t+1)) = a^(t+1)*a^(t+1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  apply hL
  · simp only [map_pow]
    rw [Nat.add_comm 1, pow_succ, pow_mul_absorbs he]
  · refine ⟨l*a^t, z*r, ?_, ?_⟩
    · have hh : (l*a^t)*a*(z*r) = l*(a^(t+1)*z)*r := calc
        _ = l*((a^t*a)*z)*r := by simp only [mul_assoc]
        _ = l*(a^(t+1)*z)*r := by rw [hx]
      rwa [hh]
    · have hh : (l*a^t)*a^(1+(t+1))*(z*r) = l*(a^(t+1)*(a^(t+1)*z))*r := calc
        _ = l*((a^t*a^(1+(t+1)))*z)*r := by simp only [mul_assoc]
        _ = _ := by rw [hy, mul_assoc (a^(t+1))]
      rwa [hh]

def IsPeriod (L : Set W) (a z : W) (n : ℕ) : Prop :=
  WordDist L z (a^n*z)

theorem isPeriod_zero : IsPeriod L a z 0 := by
  simpa only [IsPeriod, pow_zero, one_mul] using (WordDist.refl (L := L) z)

theorem isPeriod_add {i j : ℕ} (hi : IsPeriod L a z i) (hj : IsPeriod L a z j) :
    IsPeriod L a z (i+j) := by
  have h := WordDist.trans hi (WordDist.append_left hj (a^i))
  simpa only [IsPeriod, pow_add, mul_assoc] using h

theorem isPeriod_sub (hL : WordSubst L s) (hleft : s a * s z = s z)
    (hw : ∃ l r, l*z*r ∈ L) {i j : ℕ} (hij : i ≤ j)
    (hi : IsPeriod L a z i) (hj : IsPeriod L a z j) :
    IsPeriod L a z (j-i) := by
  obtain ⟨l,r,hw⟩ := hw
  exact period_of_common_context hL hleft hij (hi l r |>.mp hw) (hj l r |>.mp hw)

/-- The period set is either just zero or all multiples of one
positive integer. Every use of subtraction is witnessed. -/
theorem period_set (hL : WordSubst L s) (hleft : s a * s z = s z)
    (hw : ∃ l r, l*z*r ∈ L) :
    (∀ n, IsPeriod L a z n ↔ n = 0) ∨
      (∃ d > 0, ∀ n, IsPeriod L a z n ↔ d ∣ n) := by
  classical
  by_cases he : ∃ n, 0 < n ∧ IsPeriod L a z n
  · let d := Nat.find he
    have hd : 0 < d := (Nat.find_spec he).1
    have hp : IsPeriod L a z d := (Nat.find_spec he).2
    have hmul (k : ℕ) : IsPeriod L a z (d*k) := by
      induction k with
      | zero => exact isPeriod_zero
      | succ k ih => rw [Nat.mul_succ]; exact isPeriod_add ih hp
    refine Or.inr ⟨d,hd,fun n => ⟨?_,?_⟩⟩
    · intro hn
      have heq := Nat.mod_add_div n d
      have hle : d*(n/d) ≤ n := by omega
      have hrem := isPeriod_sub hL hleft hw hle (hmul (n/d)) hn
      have hh : n-d*(n/d) = n%d := by omega
      rw [hh] at hrem
      apply Nat.dvd_of_mod_eq_zero
      by_contra hnz
      have hmin : d ≤ n%d := Nat.find_min' he ⟨Nat.pos_of_ne_zero hnz,hrem⟩
      exact (Nat.not_le_of_gt (Nat.mod_lt _ hd)) hmin
    · rintro ⟨k,rfl⟩
      exact hmul k
  · refine Or.inl fun n => ⟨?_,?_⟩
    · intro h
      by_cases hn : n=0
      · exact hn
      · exact (he ⟨n,Nat.pos_of_ne_zero hn,h⟩).elim
    · rintro rfl
      exact isPeriod_zero

/-- In a context with an accepted exponent i, the absolute
difference completely determines which other exponents are accepted. -/
theorem accepted_iff_period (hL : WordSubst L s) (hleft : s a * s z = s z)
    {l r : W} (i j : ℕ) (hi : l*(a^i*z)*r ∈ L) :
    l*(a^j*z)*r ∈ L ↔ IsPeriod L a z (max i j - min i j) := by
  have bridge {p q : ℕ} (hpq : p ≤ q) :
      IsPeriod L a z (q-p) → WordDist L (a^p*z) (a^q*z) := by
    intro hd
    have hh := WordDist.append_left hd (a^p)
    simpa only [← mul_assoc (a^p), ← pow_add, Nat.add_sub_of_le hpq] using hh
  rcases le_total i j with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact ⟨fun hj => period_of_common_context hL hleft h hi hj,
      fun hd => (bridge h hd l r).mp hi⟩
  · rw [max_eq_left h, min_eq_right h]
    exact ⟨fun hj => period_of_common_context hL hleft h hj hi,
      fun hd => (bridge h hd l r).mpr hi⟩

end Difference

end KuriyamaMathlib.Foundation.FixedTyping
