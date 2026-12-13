import P13.LowerSourceDifference

/-! An interior displayed marker fixes the ordinal of a whole
band in its second occurrence. The first visible suffix and the
last visible prefix must be wider than their outer pads. The
strict inequalities below exclude both nonexistent end tokens. -/
namespace P13.Lower

theorem shifted_band_fits {left right width count j span q pre suf : ℕ}
    (hSpan : 3≤span)
    (hLeftLength : left<pre)
    (hRightLength : right<suf)
    (hLeft : q+pre ≤ left+j*width)
    (hRight : left+(j+(span-2))*width+suf ≤ left+count*width+right) :
    ∃ i, i+1=j ∧ i+span≤count ∧ q<left+j*width := by
  have hj : 0<j := by
    by_contra! h
    have h0 : j=0 := by omega
    rw [h0,Nat.zero_mul,Nat.add_zero] at hLeft
    omega
  let i := j-1
  have hI : i+1=j := Nat.sub_add_cancel hj
  have hFit : j+(span-2)<count := by
    by_contra! hh
    have h := Nat.mul_le_mul_right width hh
    omega
  exact ⟨i,hI,by omega,by omega⟩

/-- Transport from the common readable marker coordinate to the
readable coordinates of the first tag, or any later visible tag.
This needs no equality of the surrounding remainders. -/
theorem marker_relative_coordinate {src dest markSrc markDest t : ℕ}
    (hMark : src+markSrc=dest+markDest) :
    src+(markSrc+t)=dest+(markDest+t) := by omega

end P13.Lower
