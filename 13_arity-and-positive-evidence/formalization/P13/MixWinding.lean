import P13.MixLevels
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Abs

/-! The quotient by the multiples of a vector P. A closed path in the quotient has a displacement kP. A
path with k ≥ 2 contains a factor with displacement P. -/
namespace P13.Mix

open Finset

abbrev cyc (P : V) : AddSubgroup V := AddSubgroup.zmultiples P

theorem mem_cyc {P w : V} : w ∈ cyc P ↔ ∃ k : ℤ, k • P = w := AddSubgroup.mem_zmultiples_iff

/-- The ray to the right of the origin. -/
def ray (w : V) : ℤ := if w.2 = 0 ∧ 0 ≤ w.1 then 1 else 0

/-- The sum of the translates of the ray. -/
def rays (P w : V) : ℤ := if P.2 ∣ w.2 ∧ 0 ≤ w.1 - (w.2 / P.2) * P.1 then 1 else 0

theorem ray_gauge : Gauge (⊥ : AddSubgroup V) ray where
  step := by rintro w h; rw [AddSubgroup.mem_bot.mp h]; decide
  flat := by
    rintro ⟨x, y⟩ h
    have h : ¬ (x = 0 ∧ y = 0) := fun e => h (AddSubgroup.mem_bot.mpr (Prod.ext e.1 e.2))
    simp only [ray, Prod.mk_sub_mk, sub_zero]
    congr 1
    simp only [eq_iff_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega
  per := by intro w h hh; rw [AddSubgroup.mem_bot.mp hh, add_zero]

theorem rays_gauge {P : V} (hP : P.2 ≠ 0) : Gauge (cyc P) (rays P) where
  step := by
    intro w h
    obtain ⟨k, rfl⟩ := mem_cyc.mp h
    have e : k * P.2 / P.2 = k := Int.mul_ediv_cancel k hP
    simp [rays, e]
  flat := by
    intro w h
    simp only [rays, Prod.snd_sub, Prod.fst_sub, sub_zero]
    congr 1
    simp only [eq_iff_iff, and_congr_right_iff]
    intro hd
    have h1 : w.1 - w.2 / P.2 * P.1 ≠ 0 := by
      intro h0
      refine h (mem_cyc.mpr ⟨w.2 / P.2, Prod.ext ?_ ?_⟩)
      · simp; omega
      · simpa using Int.ediv_mul_cancel hd
    constructor <;> intro _ <;> omega
  per := by
    intro w h hh
    obtain ⟨k, rfl⟩ := mem_cyc.mp hh
    have e1 : (w.2 + k * P.2) / P.2 = w.2 / P.2 + k := Int.add_mul_ediv_right _ _ hP
    have e2 : P.2 ∣ w.2 + k * P.2 ↔ P.2 ∣ w.2 := (Int.dvd_add_left (Dvd.intro_left k rfl))
    have e3 : w.1 + k * P.1 - (w.2 / P.2 + k) * P.1 = w.1 - w.2 / P.2 * P.1 := by ring
    simp only [rays, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e1, e2, e3]

/-- Finitely many translates of the ray suffice at each point. -/
theorem ray_sum {P : V} (hP : P.2 ≠ 0) (u : V) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∑ k ∈ Icc (-K : ℤ) K, ray (u + k • P) = rays P u := by
  by_cases hd : P.2 ∣ u.2
  · obtain ⟨q, hq⟩ := hd
    refine ⟨q.natAbs, fun K hK => ?_⟩
    have e : u.2 / P.2 = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hP
    rw [Finset.sum_eq_single (-q)]
    · have h2 : u.2 + -q * P.2 = 0 := by rw [hq]; ring
      have h1 : u.1 + -q * P.1 = u.1 - q * P.1 := by ring
      simp only [ray, rays, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e, h2,
        h1, true_and]
      rw [if_congr (and_iff_right (Dvd.intro q hq.symm)).symm rfl rfl]
    · intro k _ hk
      have h2 : u.2 + k * P.2 ≠ 0 := by
        intro h0
        have : P.2 * (q + k) = 0 := by rw [hq] at h0; linarith
        rcases mul_eq_zero.mp this with h | h
        · exact hP h
        · omega
      simp [ray, h2]
    · intro h; exact absurd (mem_Icc.mpr (by omega)) h
  · refine ⟨0, fun K _ => ?_⟩
    rw [rays, if_neg fun h => hd h.1]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h2 : u.2 + k * P.2 ≠ 0 := fun h0 => hd ⟨-k, by linarith⟩
    simp [ray, h2]

theorem up_sum {P : V} (hP : P.2 ≠ 0) (w : Word3) : ∀ v z,
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∑ k ∈ Icc (-K : ℤ) K, up ray v w (z + k • P) = up (rays P) v w z := by
  induction w with
  | nil => intro v z; exact ⟨0, fun K _ => by simp [up]⟩
  | cons s w ih =>
    intro v z
    obtain ⟨K₁, h1⟩ := ih (v + vec s) z
    obtain ⟨K₂, h2⟩ := ray_sum hP (z - v)
    obtain ⟨K₃, h3⟩ := ray_sum hP (z - v + (1, 1))
    refine ⟨K₁ + K₂ + K₃, fun K hK => ?_⟩
    simp only [up, sum_add_distrib, h1 K (by omega)]
    congr 1
    have e1 : ∀ k : ℤ, z + k • P - v = z - v + k • P := fun k => by abel
    have e2 : ∀ k : ℤ, z - v + k • P + (1, 1) = z - v + (1, 1) + k • P := fun k => by abel
    simp only [e1, e2]
    fin_cases s
    · simp
    · simpa using h2 K (by omega)
    · exact h3 K (by omega)

theorem dn_sum {P : V} (hP : P.2 ≠ 0) (w : Word3) : ∀ v z,
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∑ k ∈ Icc (-K : ℤ) K, dn ray v w (z + k • P) = dn (rays P) v w z := by
  induction w with
  | nil => intro v z; exact ⟨0, fun K _ => by simp [dn]⟩
  | cons s w ih =>
    intro v z
    obtain ⟨K₁, h1⟩ := ih (v + vec s) z
    obtain ⟨K₂, h2⟩ := ray_sum hP (z - v)
    obtain ⟨K₃, h3⟩ := ray_sum hP (z - v + (0, 1))
    refine ⟨K₁ + K₂ + K₃, fun K hK => ?_⟩
    simp only [dn, sum_add_distrib, h1 K (by omega)]
    congr 1
    have e1 : ∀ k : ℤ, z + k • P - v = z - v + k • P := fun k => by abel
    have e2 : ∀ k : ℤ, z - v + k • P + (0, 1) = z - v + (0, 1) + k • P := fun k => by abel
    simp only [e1, e2]
    fin_cases s
    · simp
    · simpa using h2 K (by omega)
    · exact h3 K (by omega)

theorem up_append (g : V → ℤ) (α β : Word3) : ∀ v z,
    up g v (α ++ β) z = up g v α z + up g (v + disp α) β z := by
  induction α with
  | nil => intro v z; simp [up]
  | cons s α ih => intro v z; simp only [List.cons_append, up, ih, disp_cons, add_assoc]

theorem dn_append (g : V → ℤ) (α β : Word3) : ∀ v z,
    dn g v (α ++ β) z = dn g v α z + dn g (v + disp α) β z := by
  induction α with
  | nil => intro v z; simp [dn]
  | cons s α ih => intro v z; simp only [List.cons_append, dn, ih, disp_cons, add_assoc]

/-! ### Far to the left and far to the right -/

theorem ray_left (u : V) : ∃ M : ℤ, ∀ x ≤ M, ray (u + (x, 0)) = 0 :=
  ⟨-u.1 - 1, fun x hx => by simp only [ray, Prod.fst_add]; rw [if_neg]; omega⟩

theorem rays_left (P u : V) : ∃ M : ℤ, ∀ x ≤ M, rays P (u + (x, 0)) = 0 :=
  ⟨-u.1 + u.2 / P.2 * P.1 - 1, fun x hx => by
    simp only [rays, Prod.fst_add, Prod.snd_add, add_zero]; rw [if_neg]; omega⟩

theorem rays_right (P u : V) : ∃ M : ℤ, ∀ x ≥ M, rays P (u + (x, 0)) = if P.2 ∣ u.2 then 1 else 0 :=
  ⟨-u.1 + u.2 / P.2 * P.1, fun x hx => by
    simp only [rays, Prod.fst_add, Prod.snd_add, add_zero]
    exact if_congr (and_iff_left (by omega)) rfl rfl⟩

theorem up_left {g : V → ℤ} (hg : ∀ u : V, ∃ M : ℤ, ∀ x ≤ M, g (u + (x, 0)) = 0) (w : Word3) : ∀ v,
    ∃ M : ℤ, ∀ x ≤ M, up g v w (x, 0) = 0 := by
  induction w with
  | nil => intro v; exact ⟨0, fun _ _ => rfl⟩
  | cons s w ih =>
    intro v
    obtain ⟨M₁, h1⟩ := ih (v + vec s)
    obtain ⟨M₂, h2⟩ := hg (-v)
    obtain ⟨M₃, h3⟩ := hg (-v + (1, 1))
    refine ⟨min M₁ (min M₂ M₃), fun x hx => ?_⟩
    have e1 : ((x, 0) : V) - v = -v + (x, 0) := by abel
    have e2 : -v + ((x, 0) : V) + (1, 1) = -v + (1, 1) + (x, 0) := by abel
    simp only [up, h1 x (by omega), e1, e2, h2 x (by omega), h3 x (by omega)]
    fin_cases s <;> rfl

theorem div_step {n : ℤ} (hn : 0 < n) (a : ℤ) : a / n - (a - 1) / n = if n ∣ a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [Int.mul_ediv_cancel_left q hn.ne']
    have : (n * q - 1) / n = q - 1 := by
      have := (Int.ediv_emod_unique (a := n * q - 1) (b := n) (r := n - 1) (q := q - 1) hn).mpr
        ⟨by ring, by omega, by omega⟩
      exact this.1
    omega
  · have h1 := Int.emod_nonneg a hn.ne'
    have h2 := Int.emod_lt_of_pos a hn
    have h3 : a % n ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
    have h4 := Int.emod_add_ediv a n
    have := (Int.ediv_emod_unique (a := a - 1) (b := n) (r := a % n - 1) (q := a / n) hn).mpr
      ⟨by linarith, by omega, by omega⟩
    rw [this.1, sub_self]

theorem up_right {P : V} (hP : P.2 ≠ 0) (w : Word3) : ∀ v, ∃ M : ℤ, ∀ x ≥ M,
    up (rays P) v w (x, 0) = -(v + disp w).2 / |P.2| - -v.2 / |P.2| := by
  have hn : 0 < |P.2| := abs_pos.mpr hP
  induction w with
  | nil => intro v; exact ⟨0, fun _ _ => by simp [up]⟩
  | cons s w ih =>
    intro v
    obtain ⟨M₁, h1⟩ := ih (v + vec s)
    obtain ⟨M₂, h2⟩ := rays_right P (-v)
    obtain ⟨M₃, h3⟩ := rays_right P (-v + (1, 1))
    refine ⟨max M₁ (max M₂ M₃), fun x hx => ?_⟩
    have e1 : ((x, 0) : V) - v = -v + (x, 0) := by abel
    have e2 : -v + ((x, 0) : V) + (1, 1) = -v + (1, 1) + (x, 0) := by abel
    simp only [up, h1 x (by omega), e1, e2, h2 x (by omega), h3 x (by omega), disp_cons, ← add_assoc]
    have d1 := div_step hn (-v.2)
    have d2 := div_step hn (-v.2 + 1)
    simp only [abs_dvd, add_sub_cancel_right] at d1 d2
    fin_cases s
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, vec1, Prod.snd_add, Prod.snd_neg]
      rw [show -(v.2 + 1) = -v.2 - 1 by ring]
      linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, vec2, Prod.snd_add, Prod.snd_neg]
      rw [show -(v.2 + -1) = -v.2 + 1 by ring]
      linarith

/-- The numbers 0 and -k (times the sign of the height of P) occur. -/
theorem ends {P : V} (hP : P.2 ≠ 0) {w : Word3} {k : ℤ} (hw : disp w = k • P) (v : V) :
    (∃ z, up (rays P) v w z = 0) ∧ ∃ z, up (rays P) v w z = -(k * P.2.sign) := by
  obtain ⟨M, h⟩ := up_left (rays_left P) w v
  obtain ⟨M', h'⟩ := up_right hP w v
  refine ⟨⟨_, h M le_rfl⟩, _, (h' M' le_rfl).trans ?_⟩
  have hn : |P.2| ≠ 0 := abs_ne_zero.mpr hP
  have e : -(v + disp w).2 = -v.2 + -(k * P.2.sign) * |P.2| := by
    rw [hw]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have := Int.sign_mul_abs P.2
    linear_combination k * this
  rw [e, Int.add_mul_ediv_right _ _ hn]; ring

theorem sign_unit {P : V} (hP : P.2 ≠ 0) : P.2.sign = 1 ∨ P.2.sign = -1 := by
  rcases lt_or_gt_of_ne hP with h | h
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
  · exact Or.inl (Int.sign_eq_one_of_pos h)

/-- A simple closed path in the quotient winds at most once. -/
theorem simple_winding {P : V} (hP : P.2 ≠ 0) {w : Word3} {k : ℤ} (hw : disp w = k • P)
    (hs : Simple (cyc P) w) : k ≤ 1 := by
  obtain ⟨j, h1, _⟩ := two_values (rays_gauge hP) (mem_cyc.mpr ⟨k, hw.symm⟩) hs 0
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := ends hP hw 0
  have a := h1 z
  have b := h1 z'
  rw [hz] at a
  rw [hz'] at b
  rcases sign_unit hP with h | h <;> rw [h] at b <;> omega

/-! ### Factors with displacement P -/

/-- A factor of a word from which a middle part was removed. -/
theorem glue {α γ a b c : Word3} (h : α ++ γ = a ++ b ++ c) :
    (∃ c', α = a ++ b ++ c' ∧ c = c' ++ γ) ∨ (∃ a', γ = a' ++ b ++ c ∧ a = α ++ a') ∨
      ∃ b₁ b₂, b = b₁ ++ b₂ ∧ α = a ++ b₁ ∧ γ = b₂ ++ c := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', e1, e2⟩ | ⟨c', e1, e2⟩
  · exact Or.inr (Or.inl ⟨a', by rw [e2, List.append_assoc], e1⟩)
  · rcases List.append_eq_append_iff.mp e2 with ⟨d, e3, e4⟩ | ⟨d, e3, e4⟩
    · exact Or.inl ⟨d, by rw [e1, e3, List.append_assoc], e4⟩
    · exact Or.inr (Or.inr ⟨c', d, e3, e1, e4⟩)

/-- A nonempty factor with displacement jP, j ≤ 0. -/
def Back (P : V) (w β : Word3) : Prop :=
  β ≠ [] ∧ ∃ α γ j, w = α ++ β ++ γ ∧ disp β = j • P ∧ j ≤ (0 : ℤ)

theorem longest_back {P : V} {w : Word3} (h : ∃ β, Back P w β) :
    ∃ β, Back P w β ∧ ∀ β', Back P w β' → β'.length ≤ β.length := by
  classical
  have hb : ∀ β, Back P w β → β.length ≤ w.length := by
    rintro β ⟨_, α, γ, j, e, _⟩; rw [e]; simp; omega
  let p : ℕ → Prop := fun n => ∃ β, Back P w β ∧ β.length = n
  obtain ⟨β₀, h0⟩ := h
  obtain ⟨β, h1, h2⟩ := Nat.findGreatest_spec (P := p) (hb β₀ h0) ⟨β₀, h0, rfl⟩
  exact ⟨β, h1, fun β' h' => by
    rw [h2]; exact Nat.le_findGreatest (hb β' h') ⟨β', h', rfl⟩⟩

/-- Removing the longest such factor creates no new factor with displacement P, up to j = 0. -/
theorem back_removed {P : V} {w α β γ : Word3} {j : ℤ} (hw : w = α ++ β ++ γ) (h0 : β ≠ [])
    (hj : disp β = j • P) (hj0 : j ≤ 0) (hmax : ∀ β', Back P w β' → β'.length ≤ β.length)
    {a b c : Word3} (h : α ++ γ = a ++ b ++ c) (hb0 : b ≠ []) (hb : disp b = P) :
    ∃ a' b' c', w = a' ++ b' ++ c' ∧ disp b' = P ∧ (j < 0 → a' ≠ [] ∨ c' ≠ []) := by
  rcases glue h with ⟨c', e1, _⟩ | ⟨a', e1, _⟩ | ⟨b₁, b₂, e1, e2, e3⟩
  · exact ⟨a, b, c' ++ β ++ γ, by rw [hw, e1]; simp, hb, fun _ => Or.inr (by simp [h0])⟩
  · exact ⟨α ++ β ++ a', b, c, by rw [hw, e1]; simp, hb, fun _ => Or.inl (by simp [h0])⟩
  · have hd : disp (b₁ ++ β ++ b₂) = (1 + j) • P := by
      rw [e1, disp_append] at hb
      rw [disp_append, disp_append, hj, add_zsmul, one_zsmul, ← hb]; abel
    have hw' : w = a ++ (b₁ ++ β ++ b₂) ++ c := by rw [hw, e2, e3]; simp
    rcases hj0.lt_or_eq with hlt | rfl
    · have := hmax (b₁ ++ β ++ b₂) ⟨by simp [h0], a, c, 1 + j, hw', hd, by omega⟩
      rw [e1] at hb0
      have h3 : b₁.length + b₂.length ≠ 0 := by
        intro h3
        exact hb0 (List.length_eq_zero_iff.mp (by simpa using h3))
      simp only [List.length_append] at this
      omega
    · exact ⟨a, _, c, hw', by simpa using hd, fun h => absurd h (lt_irrefl 0)⟩

theorem ne_nil_of_disp {P : V} (hP : P.2 ≠ 0) {b : Word3} (hb : disp b = P) : b ≠ [] := by
  rintro rfl; apply hP; rw [← hb]; rfl

/-- A path that winds at least twice contains a part that winds exactly once. -/
theorem winds_once {P : V} (hP : P.2 ≠ 0) : ∀ (n : ℕ) (w : Word3) (k : ℤ), w.length = n → disp w = k • P →
    2 ≤ k → ∃ α β γ, w = α ++ β ++ γ ∧ disp β = P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w k hn hw hk
    by_cases hback : ∃ β, Back P w β
    · obtain ⟨β, ⟨h0, α, γ, j, e, hj, hj0⟩, hmax⟩ := longest_back hback
      have h1 : disp (α ++ γ) = (k - j) • P := by
        rw [sub_zsmul, ← hw, ← hj, e]; simp only [disp_append]; abel
      have hl : (α ++ γ).length < n := by
        have := List.length_pos_of_ne_nil h0
        rw [← hn, e]; simp; omega
      obtain ⟨a, b, c, h2, h3⟩ := ih _ hl _ (k - j) rfl h1 (by omega)
      obtain ⟨a', b', c', h4, h5, _⟩ := back_removed e h0 hj hj0 hmax h2 (ne_nil_of_disp hP h3) h3
      exact ⟨a', b', c', h4, h5⟩
    · have hns : ¬ Simple (cyc P) w := fun hs => by
        have := simple_winding hP hw hs; omega
      unfold Simple at hns
      push_neg at hns
      obtain ⟨α, β, γ, e, h0, hβ, hprop⟩ := hns
      obtain ⟨j, hj⟩ := mem_cyc.mp hβ
      have hj1 : 1 ≤ j := by
        by_contra h
        exact hback ⟨β, h0, α, γ, j, e, hj.symm, by omega⟩
      rcases hj1.eq_or_lt with rfl | hj2
      · exact ⟨α, β, γ, e, by rw [← hj, one_zsmul]⟩
      · have hl : β.length < n := by
          have h3 : α.length + γ.length ≠ 0 := by
            intro h3
            have h4 : α = [] := List.length_eq_zero_iff.mp (by omega)
            exact hprop h4 (List.length_eq_zero_iff.mp (by omega))
          rw [← hn, e]; simp; omega
        obtain ⟨a, b, c, h2, h3⟩ := ih _ hl β j rfl hj.symm (by omega)
        exact ⟨α ++ a, b, c ++ γ, by rw [e, h2]; simp, h3⟩

/-- A path from the origin to P without a closed part and without a proper part with displacement P is
simple in the quotient. -/
theorem simple_of_irreducible {P : V} (hP : P.2 ≠ 0) {w : Word3} (hw : disp w = P)
    (h0 : ∀ α β γ, w = α ++ β ++ γ → disp β = 0 → β = [])
    (h1 : ∀ α β γ, w = α ++ β ++ γ → disp β = P → α = [] ∧ γ = []) : Simple (cyc P) w := by
  by_cases hback : ∃ β, Back P w β
  · exfalso
    obtain ⟨β, ⟨hne, α, γ, j, e, hj, hj0⟩, hmax⟩ := longest_back hback
    have hj' : j < 0 := by
      refine lt_of_le_of_ne hj0 ?_
      rintro rfl
      exact hne (h0 α β γ e (by simpa using hj))
    have h2 : disp (α ++ γ) = (1 - j) • P := by
      rw [sub_zsmul, one_zsmul, ← hj]
      nth_rewrite 1 [← hw]
      rw [e]; simp only [disp_append]; abel
    obtain ⟨a, b, c, h3, h4⟩ := winds_once hP _ _ (1 - j) rfl h2 (by omega)
    obtain ⟨a', b', c', h5, h6, h7⟩ := back_removed e hne hj hj0 hmax h3 (ne_nil_of_disp hP h4) h4
    obtain ⟨r1, r2⟩ := h1 a' b' c' h5 h6
    rcases h7 hj' with h | h <;> contradiction
  · intro α β γ e hne hβ
    obtain ⟨j, hj⟩ := mem_cyc.mp hβ
    have hj1 : 1 ≤ j := by
      by_contra h
      exact hback ⟨β, hne, α, γ, j, e, hj.symm, by omega⟩
    rcases hj1.eq_or_lt with rfl | hj2
    · exact h1 α β γ e (by rw [← hj, one_zsmul])
    · obtain ⟨a, b, c, h2, h3⟩ := winds_once hP _ β j rfl hj.symm (by omega)
      obtain ⟨r1, r2⟩ := h1 (α ++ a) b (c ++ γ) (by rw [e, h2]; simp) h3
      exact ⟨(List.append_eq_nil_iff.mp r1).1, (List.append_eq_nil_iff.mp r2).2⟩

end P13.Mix
