import P13.DiagonalShortBatches

/-! Actual batch cut indices from consecutive starts. In every
group of m+2 starts the first and last are unused buffers.
The final m·p copies form the virtual exchange site. -/
namespace P13.OneHole

def batchLo (q : ℕ→ℕ) (m gap i : ℕ) := q (i*(m+2)+1)-gap
def batchHi (q : ℕ→ℕ) (m gap i : ℕ) := q (i*(m+2)+m)+gap

theorem accumulated_spacing (q : ℕ→ℕ) {N gap : ℕ}
    (hGap : ∀ i, i+1<N → q i+gap≤q (i+1)) {i : ℕ} (k : ℕ) (h : i+k<N) :
    q i+k*gap≤q (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hPrev : i+k<N := by omega
    have h1 := ih hPrev
    have h2 := hGap (i+k) (by omega)
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact (Nat.add_le_add_right h1 gap).trans h2

theorem full_batch_positions (q : ℕ→ℕ) {N gap m k : ℕ}
    (hM : 0<m) (hGap : ∀ i, i+1<N → q i+gap≤q (i+1))
    (hK : k<N/(m+2)) :
    let i := k*(m+2)
    let L := batchLo q m gap k
    let R := batchHi q m gap k
    q i≤L ∧ R≤q (i+m+1) ∧
      L+gap=q (i+1) ∧
      (m+1)*gap≤R-L ∧
      ∀ j, 0<j → j≤m → L+gap≤q (i+j) ∧ q (i+j)+gap≤R := by
  let i := k*(m+2)
  let L := batchLo q m gap k
  let R := batchHi q m gap k
  have hEnd : i+m+1<N := by
    have hh := (Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hK)).trans (Nat.div_mul_le_self N (m+2))
    rw [Nat.succ_mul] at hh
    change i+(m+2)≤N at hh
    omega
  have hFirst := hGap i (by omega)
  have hLast := hGap (i+m) hEnd
  have hSpan := accumulated_spacing q hGap (i:=i+1) (m-1) (by omega)
  rw [show i+1+(m-1)=i+m by omega] at hSpan
  have hLo : L+gap=q (i+1) := by
    change q (i+1)-gap+gap=q (i+1)
    exact Nat.sub_add_cancel (by omega)
  have hHi : R=q (i+m)+gap := rfl
  have hDel : (m+1)*gap=(m-1)*gap+gap+gap := by
    conv_lhs => rw [show m+1=m-1+1+1 by omega]
    simp only [Nat.add_mul,Nat.one_mul]
  change q i≤L ∧ R≤q (i+m+1) ∧ L+gap=q (i+1) ∧ (m+1)*gap≤R-L ∧
    ∀ j, 0<j → j≤m → L+gap≤q (i+j) ∧ q (i+j)+gap≤R
  refine ⟨by omega,by rw [hHi]; exact hLast,hLo,?_,?_⟩
  · rw [hDel]
    omega
  · intro j hj hj'
    have h1 := accumulated_spacing q hGap (i:=i+1) (j-1) (by omega)
    have h2 := accumulated_spacing q hGap (i:=i+j) (m-j) (by omega)
    rw [show i+1+(j-1)=i+j by omega] at h1
    rw [show i+j+(m-j)=i+m by omega] at h2
    omega

theorem full_batch_disjoint (q : ℕ→ℕ) {N gap m k k' : ℕ} (hM : 0<m)
    (hGap : ∀ i, i+1<N → q i+gap≤q (i+1))
    (hK : k<k') (hK' : k'<N/(m+2)) :
    batchHi q m gap k≤batchLo q m gap k' := by
  obtain ⟨_,h1,_,_,_⟩ := full_batch_positions q hM hGap (hK.trans hK')
  obtain ⟨h2,_,_,_,_⟩ := full_batch_positions q hM hGap hK'
  have hLast : k*(m+2)+m+1≤k'*(m+2) := by
    have hh := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hK)
    rw [Nat.succ_mul] at hh
    omega
  have hFit : k'*(m+2)<N := by
    have hh := (Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hK')).trans (Nat.div_mul_le_self N (m+2))
    rw [Nat.succ_mul] at hh
    omega
  have hOrd := accumulated_spacing q hGap (i:=k*(m+2)+m+1)
    (k'*(m+2)-(k*(m+2)+m+1)) (by rwa [Nat.add_sub_of_le hLast])
  rw [Nat.add_sub_of_le hLast] at hOrd
  exact h1.trans ((Nat.le_add_right _ _).trans (hOrd.trans h2))

end P13.OneHole
