import P11.LocalPeriodSitePositions

/-! A frame found in a short genuine prefix stays an actual
frame in the larger periodic run, with exactly the same literal
replacement, cuts, coordinates and original subderivation. -/

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {U R base : ℕ}

def extendWindow (v : FramedSite p Y a U base) (h : U≤R) : FramedSite p Y a R base :=
  ⟨v.site,v.insideLeft,v.insideRight.trans (by
    rw [powerWord_length,powerWord_length]
    exact Nat.mul_le_mul_right _ h)⟩

@[simp] theorem extendWindow_lo (v : FramedSite p Y a U base) (h : U≤R) :
    (v.extendWindow h).lo=v.lo := rfl

@[simp] theorem extendWindow_hi (v : FramedSite p Y a U base) (h : U≤R) :
    (v.extendWindow h).hi=v.hi := rfl

@[simp] theorem extendWindow_endCopy (v : FramedSite p Y a U base) (h : U≤R) :
    (v.extendWindow h).endCopy=v.endCopy := rfl

private theorem extend_slice (a : List A) {U R i j : ℕ} (h : U≤R)
    (hFit : i+j≤(powerWord a U).length) :
    slice (powerWord a R) i j=slice (powerWord a U) i j := by
  have hsplit : powerWord a R=powerWord a U++powerWord a (R-U) := by
    conv_lhs => rw [show R=U+(R-U) by omega,powerWord_add]
  rw [hsplit]
  simpa only [List.length_nil,Nat.zero_add,List.nil_append] using
    slice_middle ([] : List A) (powerWord a U) (powerWord a (R-U)) hFit

@[simp] theorem extendWindow_replacement (v : FramedSite p Y a U base) (alt : Parse G Y)
    (h : U≤R) : (v.extendWindow h).replacement alt=v.replacement alt := by
  have hFit := v.insideRight
  change v.offset+v.width+v.paddedRight≤(powerWord a U).length at hFit
  have hL : v.offset-v.paddedLeft+v.paddedLeft≤(powerWord a U).length := by
    have hh : v.paddedLeft≤v.offset := Nat.mod_le _ _
    omega
  change slice (powerWord a R) (v.offset-v.paddedLeft) v.paddedLeft ++ alt.yield ++
      slice (powerWord a R) (v.offset+v.width) v.paddedRight=v.replacement alt
  rw [extend_slice a h hL,extend_slice a h hFit]
  rfl

end P11.FixedTyping.LocalPeriod.FramedSite
