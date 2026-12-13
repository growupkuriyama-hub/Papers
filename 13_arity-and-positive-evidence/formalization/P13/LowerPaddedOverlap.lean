import P13.LowerBoundaryMismatch

/-! Interval geometry in the presence of fixed outer words. The
first and last gaps are included in the hypotheses; trimming them
away before proving synchronization would not be sound. -/
namespace P13.Lower

theorem padded_full_block_overlap {s k d D p n right : ℕ}
    (hn : 0<n) (hd : 0<d) (hl : s+d ≤ D) (hr : right+d ≤ D)
    (hWidth : D ≤ k) (hGap : k+2*d ≤ 2*D)
    (hFit : p+D ≤ s+(n-1)*k+D+right) :
    ∃ j<n, ∃ t, p ≤ t ∧ t+d ≤ p+D ∧ s+j*k ≤ t ∧ t+d ≤ s+j*k+D := by
  have hD : d ≤ D := by omega
  have hk : 0<k := by omega
  by_cases hLeft : p ≤ s
  · exact ⟨0,hn,s,hLeft,by omega,by simp,by simp; omega⟩
  · let j := (p-s)/k
    have hShift : p=s+(p-s) := by omega
    have hStart : s+j*k ≤ p := by
      have hh := Nat.div_mul_le_self (p-s) k
      change j*k ≤ p-s at hh
      omega
    have hEnd : p<s+(j+1)*k := by
      have hM := Nat.mod_add_div (p-s) k
      rw [Nat.mul_comm k] at hM
      change (p-s)%k+j*k=p-s at hM
      have hL := Nat.mod_lt (p-s) hk
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have hj : j<n := by
      by_contra! hb
      have hL := Nat.mul_le_mul_right k hb
      have hN : n*k=(n-1)*k+k := by
        have he : n-1+1=n := Nat.sub_add_cancel hn
        conv_lhs => rw [←he]
        rw [Nat.add_mul,Nat.one_mul]
      omega
    by_cases hf : p+d ≤ s+j*k+D
    · exact ⟨j,hj,p,le_rfl,by omega,hStart,hf⟩
    · have hNext : j+1<n := by
        by_contra! hb
        have he : j=n-1 := by omega
        rw [he] at hf
        omega
      refine ⟨j+1,hNext,s+(j+1)*k,hEnd.le,?_,le_rfl,by omega⟩
      rw [Nat.add_mul,Nat.one_mul]
      omega

end P13.Lower
