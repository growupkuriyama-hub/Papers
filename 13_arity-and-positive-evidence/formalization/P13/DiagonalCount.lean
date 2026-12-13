import P13.DescentBudget

/-! Numerical end of the diagonal proof. All exponents here are
explicit; the batch geometry must supply half retention and the
short display bound rather than assume the desired estimate. -/
namespace P13.OneHole

def diagonalCountConstant (b r γ m : ℕ) : ℕ :=
  4*(2*b^2*((m+2)*(2*exchangeBudget r γ+1))+3)+4

theorem diagonal_count_bound {b r γ m N P τ h n batches U R E : ℕ}
    (hN : 0<N) (hP : 0<P) (hτ : 0<τ) (hh : h≤P) (hE : E≤2*P)
    (hU : R/3=U)
    (hSites : U-4<(2*N*b^2*n+2*h+1)*(2*τ+2))
    (hBatch : n≤(m+2)*(2*batches+1))
    (hExchange : batches≤r+9*r.choose 3*N*(5*(γ*P)+E+1)^2) :
    R≤(3*diagonalCountConstant b r γ m+2)*N^2*τ*P^2 := by
  let K := exchangeBudget r γ
  let B := (m+2)*(2*K+1)
  let D := N^2*P^2
  have hD : 0<D := Nat.mul_pos (pow_pos hN _) (pow_pos hP _)
  have hNP : 1≤N*P^2 := Nat.mul_pos hN (pow_pos hP _)
  have hSize : 5*(γ*P)+E+1≤(5*γ+3)*P := by
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hb : batches≤K*(N*P^2) := by
    have hr : r≤r*(N*P^2) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left r hNP
    calc
      _ ≤ _ := hExchange
      _ ≤ r*(N*P^2)+9*r.choose 3*N*((5*γ+3)*P)^2 :=
        Nat.add_le_add hr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _))
      _ = _ := by
        dsimp only [K,exchangeBudget]
        rw [Nat.add_mul r _ (N*P^2),mul_pow]
        ac_rfl
  have hTotal : n≤B*(N*P^2) := by
    calc
      _ ≤ _ := hBatch
      _ ≤ (m+2)*(2*(K*(N*P^2))+(N*P^2)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hb) hNP)
      _ = _ := by
        simp only [B,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have hTerm : 2*N*b^2*n≤(2*b^2*B)*D := by
    have hp := Nat.mul_le_mul_left (2*N*b^2) hTotal
    simpa only [D,pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hp
  have hP' : P≤D := by
    have h₁ : P≤P^2 := by rw [pow_two]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right P hP
    exact h₁.trans (by simpa only [Nat.one_mul,D] using Nat.mul_le_mul_right (P^2) (show 1≤N^2 from pow_pos hN 2))
  have hHt : 2*h+1≤3*D := by omega
  have hCount : 2*N*b^2*n+2*h+1≤(2*b^2*B+3)*D := by
    rw [Nat.add_mul]
    omega
  have hSpan : (2*N*b^2*n+2*h+1)*(2*τ+2)≤(4*(2*b^2*B+3))*(D*τ) := by
    have hh := Nat.mul_le_mul hCount (show 2*τ+2≤4*τ by omega)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh
  have hAdd : 4≤4*(D*τ) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 (Nat.mul_pos hD hτ)
  have hBound : U≤diagonalCountConstant b r γ m*(D*τ) := by
    change U≤(4*(2*b^2*B+3)+4)*(D*τ)
    rw [Nat.add_mul]
    omega
  have hR : R≤3*U+2 := by omega
  have hFinal := hR.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 hBound)
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 (Nat.mul_pos hD hτ)))
  have hEq : 3*(diagonalCountConstant b r γ m*(D*τ))+2*(D*τ)=
      (3*diagonalCountConstant b r γ m+2)*N^2*τ*P^2 := by
    rw [Nat.add_mul (3*diagonalCountConstant b r γ m) 2 (N^2),Nat.add_mul,Nat.add_mul]
    dsimp only [D]
    congr 1 <;> ac_rfl
  rwa [hEq] at hFinal

end P13.OneHole
