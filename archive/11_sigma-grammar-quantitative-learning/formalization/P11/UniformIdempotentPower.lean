import P11.MinimalCorner
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Option

/-! A fixed positive exponent works for every element of a finite
semigroup after adjoining a fresh identity. This lets the super-seed
step avoid any choice of group coordinates or a separate Rees theorem. -/

namespace P11.FixedTyping

private theorem pow_idem_of_dvd {M : Type*} [Monoid M] {x : M} {d n : ℕ}
    (h : x^d*x^d=x^d) (hn : 0 < n) (hdiv : d ∣ n) :
    x^n*x^n=x^n := by
  obtain ⟨m,rfl⟩ := hdiv
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have he (k : ℕ) : (x^d)^(k+1)=x^d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k+1+1 = (k+1)+1 by rfl, pow_succ, ih, h]
  rw [pow_mul, he, h]

theorem exists_uniform_idempotent_power (M : Type*) [Monoid M] [Finite M] :
    ∃ ρ : ℕ, 0 < ρ ∧ ∀ x : M, x^ρ*x^ρ=x^ρ := by
  classical
  letI := Fintype.ofFinite M
  choose n hn hid using (fun x : M => exists_pos_idempotent_pow x)
  let ρ := ∏ x : M, n x
  have hρ : 0 < ρ := by
    apply Nat.pos_of_ne_zero
    exact Finset.prod_ne_zero_iff.mpr (fun x _ => (hn x).ne')
  exact ⟨ρ,hρ,fun x => pow_idem_of_dvd (hid x) hρ (Finset.dvd_prod_of_mem n (Finset.mem_univ x))⟩

theorem exists_uniform_semigroup_power (S : Type*) [Semigroup S] [Finite S] :
    ∃ ρ : ℕ, 0 < ρ ∧ ∀ x : S, (↑x : WithOne S)^ρ*(↑x : WithOne S)^ρ = (↑x : WithOne S)^ρ := by
  classical
  letI := Fintype.ofFinite S
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  obtain ⟨ρ,hρ,h⟩ := exists_uniform_idempotent_power (WithOne S)
  exact ⟨ρ,hρ,fun x => h x⟩

theorem MinimalIdeal.pos_pow_mem_coe {S : Type*} [Semigroup S] (K : MinimalIdeal S)
    {x : S} (hx : x ∈ K.carrier) {n : ℕ} (hn : 0 < n) :
    ∃ y ∈ K.carrier, (↑x : WithOne S)^n = (y : WithOne S) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => exact ⟨x,hx,pow_one _⟩
  | succ m ih =>
    obtain ⟨y,hy,hp⟩ := ih
    exact ⟨y*x,K.mul_mem_right hy,by rw [pow_succ,hp,WithOne.coe_mul]⟩

end P11.FixedTyping
