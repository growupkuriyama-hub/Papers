import P11.CFGInterchangeCut

/-! Convert the occupied-grid loss bound to an explicit polynomial
physical-length bound, and obtain the finite set of scales from the
shortest pure derivation height. -/

namespace P11.FixedTyping.Grid

private theorem base_le_two_power (n : ℕ) : n≤2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 0<2^n := Nat.pow_pos (by decide)
    omega

/-- A fixed base raised to the number of bad levels is bounded by
a fixed-degree polynomial in the density parameter P. -/
theorem bad_power_polynomial {B b P : ℕ} (h : 2^b≤B*P) :
    B^b≤(B*P)^B := by
  calc
    B^b ≤ (2^B)^b := Nat.pow_le_pow_left (base_le_two_power B) _
    _ = (2^b)^B := by rw [← pow_mul,← pow_mul,Nat.mul_comm B b]
    _ ≤ _ := Nat.pow_le_pow_left h _

theorem bad_power_shift {B b P : ℕ} (h : 2^b≤B*P) (j : ℕ) :
    B^(b+j)≤B^j*(B*P)^B := by
  rw [pow_add,Nat.mul_comm (B^b)]
  exact Nat.mul_le_mul_left _ (bad_power_polynomial h)

theorem padding_polynomial_bound {B b P J d₀ L₀ aLen cost : ℕ}
    (hbad : 2^b≤B*P)
    (hcost : cost≤J*(B^(b+2)+d₀)*L₀+aLen*(B^(b+1)+d₀)) :
    cost≤J*(B^2*(B*P)^B+d₀)*L₀+aLen*(B*(B*P)^B+d₀) := by
  have h₂ := Nat.add_le_add_right (bad_power_shift hbad 2) d₀
  have h₁ := Nat.add_le_add_right (bad_power_shift hbad 1) d₀
  rw [pow_one] at h₁
  exact hcost.trans (Nat.add_le_add (Nat.mul_le_mul_right L₀ (Nat.mul_le_mul_left J h₂))
    (Nat.mul_le_mul_left aLen h₁))

/-- The least covering grid power overshoots n by at most one
factor B, including the case J=0. -/
theorem exists_covering_scale {B n N : ℕ} (hB : 0<B) (hn : 0<n) (hN : n≤B^N) :
    ∃ J, J≤N ∧ n≤B^J ∧ B^J≤B*n := by
  classical
  have hx : ∃ J, n≤B^J := ⟨N,hN⟩
  let J := Nat.find hx
  have hJ : n≤B^J := Nat.find_spec hx
  refine ⟨J,Nat.find_min' hx hN,hJ,?_⟩
  cases h : J with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos hB hn
  | succ j =>
    have ht : ¬ n≤B^j := Nat.find_min hx (by change j<J; omega)
    rw [pow_succ,Nat.mul_comm (B^j)]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_not_ge ht))

end P11.FixedTyping.Grid

namespace P11.FixedTyping.BinaryCFG

variable {N A S : Type*} {G : BinaryCFG N A} {X : N} [Semigroup S]

namespace Parse

theorem yield_le_two_pow_height (p : Parse G X) : p.yield.length≤2^p.height := by
  induction p with
  | leaf => change 1 ≤ 2; decide
  | unit _ p ih =>
    simp only [Parse.yield,Parse.height]
    exact ih.trans (Nat.pow_le_pow_right (by decide) (by omega))
  | fork _ p q ihp ihq =>
    simp only [Parse.yield,List.length_append,Parse.height,pow_succ]
    have hP := ihp.trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_left p.height q.height))
    have hQ := ihq.trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_right p.height q.height))
    omega

end Parse

namespace SharedSentinels

theorem exists_cover_and_bad_bound [Fintype N] {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U : ℕ} (v : SharedSentinels p s K e P U)
    {a : A} (hp : p.PureBest a) (h : ℕ) :
    let B := 4*(h+2)
    ∃ J, J≤Fintype.card N ∧ p.yield.length≤B^J ∧ B^J≤B*p.yield.length ∧
      2^(Grid.badCount B h v.starts.toFinset J)≤B*P := by
  let B := 4*(h+2)
  have hB : 2≤B := by dsimp [B]; omega
  have hn : 0<p.yield.length := List.length_pos_of_ne_nil p.yield_ne_nil
  have hN : p.yield.length≤B^(Fintype.card N) :=
    p.yield_le_two_pow_height.trans ((Nat.pow_le_pow_right (by decide) hp.height_le_card).trans
      (Nat.pow_le_pow_left hB _))
  obtain ⟨J,hJ,hcover,hcap⟩ := Grid.exists_covering_scale (by omega : 0<B) hn hN
  exact ⟨J,hJ,hcover,hcap,v.bad_level_bound h J hcover hcap⟩

end SharedSentinels
end P11.FixedTyping.BinaryCFG
