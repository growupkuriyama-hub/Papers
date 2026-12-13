import P13.ImageDescent

/-! Constant choices for the site-count contradiction in the local
image-size descent. This is numerical, independent of constructing
the short changes that make the exchange lemma applicable. -/
namespace P13.OneHole

def exchangeBudget (r γ : ℕ) : ℕ :=
  r+9*r.choose 3*(5*γ+3)^2

def descentMultiplier (b r γ : ℕ) : ℕ :=
  3*(2*(2*b^2*exchangeBudget r γ+3)+2)

theorem descentMultiplier_positive (b r γ : ℕ) : 0<descentMultiplier b r γ := by
  unfold descentMultiplier
  omega

/-- Choose the scale with an integer constant divisible by three.
Then the geometric lower bound for the last third is incompatible
with the exchange upper bound if the image size did not drop. -/
theorem level_budget_contradiction {b r γ N P B H E ne : ℕ}
    (hN : 0<N) (hP : 0<P) (hB : 2≤B) (hH : H≤P) (hE : E≤2*P)
    (hSites : descentMultiplier b r γ*N^2*P^2*B/3-4 <
      (2*N*b^2*ne+2*H+1)*(B+2))
    (hExchange : ne≤r+9*r.choose 3*N*(5*(γ*P)+E+1)^2) : False := by
  let K := exchangeBudget r γ
  let C := 2*b^2*K+3
  have hc : descentMultiplier b r γ*N^2*P^2*B/3 = (2*C+2)*N^2*P^2*B := by
    have he : descentMultiplier b r γ*N^2*P^2*B = ((2*C+2)*N^2*P^2*B)*3 := by
      simp only [descentMultiplier,C,K,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [he,Nat.mul_div_cancel _ (by decide : 0<3)]
  have hLen : 5*(γ*P)+E+1≤(5*γ+3)*P := by
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hOne : 1≤N*P^2 := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hN (pow_pos hP 2)))
  have hrBound : r≤r*(N*P^2) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left r hOne
  have hSmall : ne≤K*(N*P^2) := by
    calc
      _ ≤ r+9*r.choose 3*N*(5*(γ*P)+E+1)^2 := hExchange
      _ ≤ r+9*r.choose 3*N*((5*γ+3)*P)^2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLen 2)) _
      _ ≤ r*(N*P^2)+9*r.choose 3*N*((5*γ+3)*P)^2 := Nat.add_le_add_right hrBound _
      _ = K*(N*P^2) := by
        simp only [K,exchangeBudget,mul_pow]
        rw [Nat.add_mul r _ (N*P^2)]
        ac_rfl
  have hMain : 2*N*b^2*ne≤(2*b^2*K)*N^2*P^2 := by
    have hh := Nat.mul_le_mul_left (2*N*b^2) hSmall
    simpa only [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  have hN' : 1≤N^2 := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (pow_pos hN 2))
  have hP' : P≤P^2 := by
    rw [pow_two]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right P hP
  have hTail : 2*H+1≤3*(N^2*P^2) := by
    have hL : P≤N^2*P^2 := hP'.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (P^2) hN')
    omega
  have hAll : 2*N*b^2*ne+2*H+1≤C*N^2*P^2 := by
    have h := Nat.add_le_add hMain hTail
    dsimp only [C]
    rw [Nat.add_mul,Nat.add_mul]
    simpa only [Nat.add_assoc,Nat.mul_assoc] using h
  have hFour : 4≤2*N^2*P^2*B := by
    have hLen : 1≤N^2*P^2 := Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (Nat.mul_pos (pow_pos hN 2) (pow_pos hP 2)))
    have h2 : 2≤2*(N^2*P^2) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hLen
    simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right 2 h2).trans (Nat.mul_le_mul_left _ hB)
  have hU : (2*N*b^2*ne+2*H+1)*(B+2)≤(2*C)*N^2*P^2*B := by
    have h := Nat.mul_le_mul hAll (show B+2≤2*B by omega)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  rw [hc] at hSites
  have he : (2*C+2)*N^2*P^2*B = (2*C)*N^2*P^2*B+2*N^2*P^2*B := by
    simp only [Nat.add_mul]
  omega

end P13.OneHole
