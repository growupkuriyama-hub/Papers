import P13.LowerAlignedBand

/-! Fix the coordinates of the destination band from a displayed
marker in its second codeword. The two out-of-range situations
would require more letters from an outer pad than it contains. -/
namespace P13.Lower

theorem destination_band {lo p q e padL padR k display span j n front back : ℕ}
    (hFront : p ≤ lo+front) (hTop : padL+front<k)
    (hBack : lo+span*k ≤ p+e+back) (hBottom : padR+back<k)
    (hBound : q+e ≤ padL+n*k+padR)
    (hMark : q+lo+(k+display)=p+padL+(j*k+display)) :
    ∃ i, i+1=j ∧ i+span ≤ n ∧ q+lo=p+(padL+i*k) := by
  have hJ : 0<j := by
    by_contra! h
    have h0 : j=0 := by omega
    rw [h0,Nat.zero_mul,Nat.zero_add] at hMark
    omega
  let i := j-1
  have hi : i+1=j := Nat.sub_add_cancel hJ
  have hiK : i*k+k=j*k := by rw [←hi,Nat.add_mul,Nat.one_mul]
  have hShift : q+lo=p+(padL+i*k) := by omega
  have hUpper : (i+span)*k ≤ n*k+(padR+back) := by
    rw [Nat.add_mul]
    omega
  have hI : i+span ≤ n := by
    by_contra! hToo
    have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hToo)
    rw [Nat.succ_mul] at h
    omega
  exact ⟨i,hi,hI,hShift⟩

end P13.Lower
