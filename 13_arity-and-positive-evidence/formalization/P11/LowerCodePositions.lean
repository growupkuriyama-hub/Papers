import P11.LowerCodeWords
import Mathlib.Data.Nat.ModEq

/-! Half-open token counts and the interval part of synchronization.
Indices are zero based. In particular, a cut at the token position
leaves that token on the right of the cut. -/

namespace P11.FixedTyping.LowerCodePositions

def flag (k o p : ℕ) : ℕ := if o < p%k then 1 else 0

def countBefore (k o p : ℕ) : ℕ := p/k + flag k o p

theorem countBefore_div (k o p : ℕ) (h : o < k) :
    countBefore k o p = (p+(k-1-o))/k := by
  have hk : 0 < k := by omega
  have hb : k-1-o < k := by omega
  rw [Nat.add_div hk, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]
  unfold countBefore flag
  split
  · have h' : k ≤ p%k + (k-1-o) := by omega
    simp [h']
  · have h' : ¬ k ≤ p%k + (k-1-o) := by omega
    simp [h']

theorem countBefore_mono {k o : ℕ} (h : o < k) : Monotone (countBefore k o) := by
  intro p q hp
  rw [countBefore_div _ _ _ h, countBefore_div _ _ _ h]
  exact Nat.div_le_div_right (Nat.add_le_add_right hp _)

theorem token_before_iff {k o p j : ℕ} (h : o < k) :
    j < countBefore k o p ↔ j*k+o < p := by
  have hk : 0 < k := by omega
  rw [countBefore_div _ _ _ h]
  have hh : j+1 ≤ (p+(k-1-o))/k ↔ (j+1)*k ≤ p+(k-1-o) :=
    Nat.le_div_iff_mul_le hk
  change (j+1 ≤ (p+(k-1-o))/k) ↔ _
  rw [hh, Nat.add_mul, Nat.one_mul]
  omega

theorem token_interval_iff {k o a b j : ℕ} (h : o < k) :
    countBefore k o a ≤ j ∧ j < countBefore k o b ↔ a ≤ j*k+o ∧ j*k+o < b := by
  rw [← not_lt, token_before_iff h, not_lt, token_before_iff h]

/-- Exact length equation with no signed subtraction of residues. -/
theorem cut_length {k o a b : ℕ} (h : o < k) (hab : a ≤ b) :
    b-a + a%k + k*flag k o b =
      k*(countBefore k o b - countBefore k o a) + b%k + k*flag k o a := by
  have hs := countBefore_mono h hab
  have hd : k*(countBefore k o b - countBefore k o a) + k*countBefore k o a =
      k*countBefore k o b := by rw [← Nat.mul_add, Nat.sub_add_cancel hs]
  simp only [countBefore, Nat.mul_add] at hd ⊢
  have ha := Nat.div_add_mod a k
  have hb := Nat.div_add_mod b k
  omega

theorem same_right_residue {k a b v j j' : ℕ}
    (ha : a+v = j*k) (hb : b+v = j'*k) : a % k = b % k := by
  apply Nat.ModEq.add_right_cancel' v
  rw [ha,hb]
  simp [Nat.ModEq]

theorem offset_at_token {k o j : ℕ} (h : o < k) :
    countBefore k o (j*k+o) = j :=
  Nat.le_antisymm (by
    by_contra! hbad
    exact (Nat.lt_irrefl _) ((token_before_iff h).mp hbad)) (by
    by_contra! hbad
    have hn := (token_before_iff (j := countBefore k o (j*k+o)) h).mpr
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hbad (by omega)) o)
    exact (Nat.lt_irrefl _) hn)

/-- The candidate long interval must overlap some designated
interval by a full base-block length. The designated intervals are
at `j*k+d`, of length D; `2*D ≥ k+2*d` accounts for both edge slivers
as well as the whole intervening gap. -/
theorem full_block_overlap {k d D p n : ℕ}
    (hd : 0 < d) (hwidth : d+D ≤ k) (hgap : k+2*d ≤ 2*D)
    (hp : p+D ≤ n*k) :
    ∃ j < n, ∃ b, p ≤ b ∧ b+d ≤ p+D ∧ j*k+d ≤ b ∧ b+d ≤ j*k+d+D := by
  have hk : 0 < k := by omega
  have hD : 2*d ≤ D := by omega
  let j := p/k
  have h₀ : j*k ≤ p := by
    have hh := Nat.div_add_mod p k
    rw [Nat.mul_comm] at hh
    dsimp [j]
    omega
  have h₁ : p < (j+1)*k := by
    have hh := Nat.div_add_mod p k
    rw [Nat.mul_comm] at hh
    rw [Nat.add_mul, Nat.one_mul]
    have hmod := Nat.mod_lt p hk
    dsimp [j]
    omega
  have hj : j < n := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  by_cases h : p+d ≤ j*k+d+D
  · refine ⟨j, hj, max p (j*k+d), le_max_left _ _, ?_, le_max_right _ _, ?_⟩
    all_goals rcases le_total p (j*k+d) with hb | hb
    all_goals first | rw [max_eq_right hb] | rw [max_eq_left hb]
    all_goals omega
  · have hn : (j+1)*k < n*k := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hj' : j+1 < n := by
      exact lt_of_not_ge (fun hbad => (not_lt_of_ge (Nat.mul_le_mul_right k hbad)) hn)
    refine ⟨j+1, hj', (j+1)*k+d, by omega, ?_, le_rfl, by omega⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

end P11.FixedTyping.LowerCodePositions
