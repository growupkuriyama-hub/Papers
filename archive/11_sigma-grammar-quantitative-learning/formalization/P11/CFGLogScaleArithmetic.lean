import P11.SentinelScaleElimination
import Mathlib.Data.Nat.Log

/-! Keep the logarithm of the radix in the scale-elimination
exponents. Both the padding cost and the interchange-record bound
use a single observer constant satisfying B ≤ 2^ell. -/

namespace P11.FixedTyping.Grid

theorem bad_power_log_bound {B bad P ell : ℕ}
    (hbase : B ≤ 2^ell) (hbad : 2^bad ≤ B*P) :
    B^bad ≤ (B*P)^ell := by
  calc
    B^bad ≤ (2^ell)^bad := Nat.pow_le_pow_left hbase _
    _ = (2^bad)^ell := by rw [← pow_mul,← pow_mul,Nat.mul_comm ell bad]
    _ ≤ _ := Nat.pow_le_pow_left hbad _

theorem padding_log_bound {B bad P ell J d₀ L₀ aLen cost : ℕ}
    (hbase : B ≤ 2^ell) (hbad : 2^bad ≤ B*P)
    (hcost : cost≤J*(B^(bad+2)+d₀)*L₀+aLen*(B^(bad+1)+d₀)) :
    cost≤J*(B^2*(B*P)^ell+d₀)*L₀+aLen*(B*(B*P)^ell+d₀) := by
  have h (j : ℕ) : B^(bad+j) ≤ B^j*(B*P)^ell := by
    rw [pow_add,Nat.mul_comm (B^bad)]
    exact Nat.mul_le_mul_left _ (bad_power_log_bound hbase hbad)
  have h₂ := Nat.add_le_add_right (h 2) d₀
  have h₁ := Nat.add_le_add_right (h 1) d₀
  rw [pow_one] at h₁
  exact hcost.trans (Nat.add_le_add (Nat.mul_le_mul_right L₀ (Nat.mul_le_mul_left J h₂))
    (Nat.mul_le_mul_left aLen h₁))

/-- Each retained level accounts for at most a fixed exponential
factor. A bound on the interchange-record count can thus be raised to
an exponent depending only on the base, not the grammar. -/
theorem pow_twice_le_of_quarter_log {B M R ell : ℕ} (hB : 0<B) (hbase : B ≤ 2^ell) (hR : 2^(M/4)≤R) :
    B^(2*M) ≤ B^6*R^(8*ell) := by
  let t := M/4
  have he : 2*M≤8*t+6 := by dsimp only [t]; omega
  calc
    B^(2*M) ≤ B^(8*t+6) := Nat.pow_le_pow_right hB he
    _ = B^6*(B^t)^8 := by rw [pow_add,Nat.mul_comm 8 t,pow_mul,Nat.mul_comm]
    _ ≤ B^6*((2^ell)^t)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left hbase _) _)
    _ = B^6*(2^t)^(8*ell) := by simp only [← pow_mul]; congr 2; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)

/-- Eliminate all logarithms and the small-family exception. The
hypothesis supplies an upper bound on the exponential count for any
eligible descending same-parity list of at least twelve good levels. -/
theorem eliminate_eligible_scales_log {B h J d₀ Λ P R ell : ℕ} (starts : Finset ℕ)
    (hB : 8≤B) (hbase : B ≤ 2^ell) (hd₀ : 0<d₀) (hΛ : Λ≤B^J)
    (hbad : 2^(badCount B h starts J)≤B*P) (hR : 4≤R)
    (hcount : ∀ (xs : List ℕ) (bit : ℕ), xs.Pairwise (· > ·) → 12≤xs.length →
      (∀ i ∈ xs, i<J ∧ Good B h starts i ∧ i%2=bit ∧ d₀≤B^i ∧ B^(i+1)+d₀≤Λ/4) →
      2^(xs.length/4)≤R) :
    Λ ≤ 8*B^8*d₀*(B*P)^ell*R^(8*ell) := by
  have hB' : 1<B := by omega
  have hB₀ : 0<B := by omega
  let bad := badCount B h starts J
  have h₁ : B^bad ≤ (B*P)^ell := bad_power_log_bound hbase hbad
  by_cases hd : d₀≤Λ/8
  · let lo := Nat.log B d₀+1
    let hi := Nat.log B (Λ/8)
    have hhi : hi≤J := by
      have ht := Nat.log_mono_right (b:=B) (show Λ/8≤B^J from (Nat.div_le_self ..).trans hΛ)
      rwa [Nat.log_pow hB'] at ht
    obtain ⟨t,ht,hcard,bit,hparity⟩ := select_interval_parity B h starts (l:=lo) hhi
    let xs := t.sort (· ≥ ·)
    have hdesc : xs.Pairwise (· > ·) :=
      ((t.sort_sorted (· ≥ ·)).and (t.sort_nodup (· ≥ ·))).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))
    have hlen : xs.length=t.card := Finset.length_sort _
    have hel (i) (hi' : i ∈ xs) :
        i<J ∧ Good B h starts i ∧ i%2=bit ∧ d₀≤B^i ∧ B^(i+1)+d₀≤Λ/4 := by
      have hx : i ∈ t := (Finset.mem_sort (· ≥ ·)).mp hi'
      obtain ⟨hj,hg⟩ := Finset.mem_filter.mp (ht hx)
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
      have hLo := (Nat.lt_pow_succ_log_self hB' d₀).le
      have hHi : B^hi≤Λ/8 := Nat.pow_log_le_self _ (by omega)
      have hb : B^(i+1)≤Λ/8 := (Nat.pow_le_pow_right hB₀ (by omega : i+1≤hi)).trans hHi
      exact ⟨hu.trans_le hhi,hg,hparity _ hx,hLo.trans (Nat.pow_le_pow_right hB₀ hl),by omega⟩
    have hrec : 2^(xs.length/4)≤R := by
      by_cases hge : 12≤xs.length
      · exact hcount xs bit hdesc hge hel
      · exact (Nat.pow_le_pow_right (by decide) (show xs.length/4≤2 by omega)).trans hR
    have hsize : hi+1≤lo+(bad+2*xs.length)+1 := by
      change hi-lo≤2*t.card+bad at hcard
      omega
    have hlo : B^lo≤B*d₀ := by
      rw [show lo=Nat.log B d₀+1 from rfl,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
    have hΛ' : Λ≤8*B^(hi+1) := by
      have hh := Nat.lt_pow_succ_log_self hB' (Λ/8)
      change Λ/8<B^(hi+1) at hh
      omega
    calc
      Λ ≤ 8*B^(hi+1) := hΛ'
      _ ≤ 8*B^(lo+(bad+2*xs.length)+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB₀ hsize)
      _ = 8*B*(B^lo*B^bad*B^(2*xs.length)) := by simp only [pow_add,pow_one]; ac_rfl
      _ ≤ 8*B*((B*d₀)*(B*P)^ell*(B^6*R^(8*ell))) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.mul_le_mul hlo h₁) (pow_twice_le_of_quarter_log hB₀ hbase hrec))
      _ = _ := by
        rw [show B^8 = B^1*B^1*B^6 by rw [← pow_add,← pow_add]]
        simp only [pow_one]
        ac_rfl
  · have hsmall : Λ≤8*d₀ := by omega
    have hP : 1 ≤ B*P := (Nat.pow_pos (by decide : 0<2)).trans_le hbad
    have hp : 1≤(B*P)^ell := Nat.pow_pos hP
    have hb : 1≤B^8 := Nat.pow_pos hB₀
    have hr : 1≤R^(8*ell) := Nat.pow_pos (by omega)
    calc
      Λ ≤ 8*d₀ := hsmall
      _ = 8*1*d₀*1*1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hb)) hp) hr

end P11.FixedTyping.Grid
