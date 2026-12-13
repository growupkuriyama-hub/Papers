import P13.DiagonalCount
import Mathlib.Tactic.Ring

/-! The selected-group density bounds the average width of a full
batch, uniformly even when the number of retained batches is small. -/
namespace P13.OneHole

def diagonalWidthConstant (b m : ℕ) : ℕ := 2*(16*b^2*(m+2)+9)

def diagonalDisplayConstant (b m r : ℕ) : ℕ := r*(1+2*diagonalWidthConstant b m*b)

theorem diagonal_width_bound {b m N τ h U n : ℕ} (hτ : 0<τ)
    (many : m+2≤n)
    (dense : U-4<(2*N*b^2*n+2*h+1)*(2*τ+2)) :
    let k := n/(m+2)
    let P := (2*h+1+N)*τ
    2*(U/k+1)≤diagonalWidthConstant b m*P := by
  let k := n/(m+2)
  let P := (2*h+1+N)*τ
  have hk : 0<k := Nat.div_pos many (by omega)
  have hP : 0<P := Nat.mul_pos (by omega) hτ
  have hn : n≤2*k*(m+2) := by
    have h := Nat.mod_add_div n (m+2)
    change n%(m+2)+(m+2)*k=n at h
    have hmod := Nat.mod_lt n (show 0<m+2 by omega)
    have hv := Nat.mul_le_mul_left (m+2) (Nat.succ_le_of_lt hk)
    simp only [Nat.mul_succ,Nat.mul_one] at hv
    rw [Nat.mul_comm (2*k) (m+2),Nat.two_mul,Nat.mul_add]
    omega
  let C := 4*b^2*(m+2)+1
  let H := 2*h+1+N
  have hc1 : 2*N*b^2*n≤(C-1)*N*k := by
    have hx := Nat.mul_le_mul_left (2*N*b^2) hn
    have hC : C-1=4*b^2*(m+2) := by dsimp only [C]; omega
    rw [hC]
    calc
      _ ≤ _ := hx
      _ = _ := by ring
  have hc2 : 2*N*b^2*n+2*h+1≤C*H*k := by
    have ha : N*k≤H*k := Nat.mul_le_mul_right _ (show N≤H from Nat.le_add_left _ _)
    have hb := Nat.mul_le_mul_left (C-1) ha
    have hd : 2*h+1≤H*k := (show 2*h+1≤H from Nat.le_add_right _ _).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left H hk)
    have he : C-1+1=C := Nat.sub_add_cancel (by dsimp only [C]; omega)
    calc
      _ = 2*N*b^2*n+(2*h+1) := by omega
      _ ≤ (C-1)*(H*k)+1*(H*k) := by rw [Nat.one_mul]; exact Nat.add_le_add (hc1.trans (by simpa only [Nat.mul_assoc] using hb)) hd
      _ = _ := by rw [←Nat.add_mul,he,Nat.mul_assoc]
  have hBound : (2*N*b^2*n+2*h+1)*(2*τ+2)≤(4*C)*P*k := by
    refine (Nat.mul_le_mul hc2 (show 2*τ+2≤4*τ by omega)).trans_eq ?_
    change (C*H*k)*(4*τ)=4*C*(H*τ)*k
    ring
  have hExtra : 4≤4*(P*k) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 (Nat.mul_pos hP hk)
  have hTotal : U≤(4*C+4)*P*k := by
    have he : (4*C+4)*P*k=4*C*P*k+4*(P*k) := by ring
    rw [he]
    omega
  have hDiv : U/k≤(4*C+4)*P :=
    (Nat.div_le_div_right hTotal).trans_eq (Nat.mul_div_cancel _ hk)
  have hC : 4*C+4=16*b^2*(m+2)+8 := by dsimp only [C]; ring
  have hOut : U/k+1≤(16*b^2*(m+2)+9)*P := by
    rw [hC] at hDiv
    have he : (16*b^2*(m+2)+9)*P=(16*b^2*(m+2)+8)*P+P := by ring
    rw [he]
    omega
  simpa only [diagonalWidthConstant,Nat.mul_assoc] using Nat.mul_le_mul_left 2 hOut

theorem diagonal_display_bound {b m r z W H P : ℕ} (hW : W≤diagonalWidthConstant b m*P)
    (hz : z≤W*b) (hH : H≤P) :
    r*(z+H+W*b)≤diagonalDisplayConstant b m r*P := by
  unfold diagonalDisplayConstant
  have hWB := Nat.mul_le_mul_right b hW
  refine (Nat.mul_le_mul_left r (Nat.add_le_add (Nat.add_le_add (hz.trans hWB) hH) hWB)).trans_eq ?_
  ring

end P13.OneHole
