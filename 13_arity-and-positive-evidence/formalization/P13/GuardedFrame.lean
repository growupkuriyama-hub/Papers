import P13.SiteReplay
import P11.LocalPeriodSitePositions

/-! An extra whole copy on each side is a literal guard, not a
new parse node. The padded replacement spells the actual graft
with precisely the original material outside the padded site. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {R base : ℕ}

structure GuardedFrame (p : Parse G X) (Y : N) (a : List A) (R base : ℕ) where
  frame : FramedSite p Y a R base
  leftGuard : a.length≤frame.offset-frame.paddedLeft
  rightGuard : frame.offset+frame.width+frame.paddedRight+a.length≤R*a.length

namespace GuardedFrame

def lo (w : GuardedFrame p Y a R base) := w.frame.lo-a.length
def hi (w : GuardedFrame p Y a R base) := w.frame.hi+a.length

private theorem slice_aligned_copy {i : ℕ} (ha : 0<a.length)
    (h : i+a.length≤R*a.length) (hi : i%a.length=0) :
    slice (powerWord a R) i a.length=a := by
  have hR : 0<R := by
    by_contra hr
    have h0 : R=0 := by omega
    rw [h0,Nat.zero_mul] at h
    omega
  have h0 : 0+a.length≤R*a.length := by omega
  have hh := slice_same_phase a h h0 (hi.trans (Nat.zero_mod _).symm)
  cases R with
  | zero => omega
  | succ R =>
    rw [hh]
    simp only [slice,List.drop_zero,powerWord,List.take_left]

theorem left_copy (w : GuardedFrame p Y a R base) {u v : List A}
    (ha : 0<a.length) (hu : u.length=base) (hWord : p.yield=u++powerWord a R++v) :
    slice p.yield w.lo a.length=a := by
  have hF : w.lo=base+(w.frame.offset-w.frame.paddedLeft-a.length) := by
    have hL := w.leftGuard
    unfold lo FramedSite.lo
    omega
  have hI : (w.frame.offset-w.frame.paddedLeft-a.length)+a.length≤R*a.length := by
    have hh : w.frame.offset+w.frame.width+w.frame.paddedRight≤R*a.length := by
      simpa only [powerWord_length] using w.frame.insideRight
    have hw := w.leftGuard
    omega
  have hU : w.lo=u.length+(w.frame.offset-w.frame.paddedLeft-a.length) := by rw [hu,hF]
  rw [hWord,hU,slice_middle u _ v (by simpa only [powerWord_length] using hI)]
  apply slice_aligned_copy ha hI
  have he : w.frame.offset-w.frame.paddedLeft-a.length=(w.frame.startCopy-1)*a.length := by
    have hh := w.frame.lo_eq_mul ha
    have hL := w.leftGuard
    unfold FramedSite.lo at hh
    have he : w.frame.offset-w.frame.paddedLeft=w.frame.startCopy*a.length := by omega
    rw [he,Nat.sub_mul,Nat.one_mul]
  rw [he,Nat.mul_mod_left]

theorem right_copy (w : GuardedFrame p Y a R base) {u v : List A}
    (ha : 0<a.length) (hu : u.length=base) (hWord : p.yield=u++powerWord a R++v) :
    slice p.yield w.frame.hi a.length=a := by
  have hh : w.frame.hi=base+(w.frame.offset+w.frame.width+w.frame.paddedRight) := by
    unfold FramedSite.hi
    omega
  have hI := w.rightGuard
  have hU : w.frame.hi=u.length+(w.frame.offset+w.frame.width+w.frame.paddedRight) := by rw [hu,hh]
  rw [hWord,hU,slice_middle u _ v (by simpa only [powerWord_length] using hI)]
  apply slice_aligned_copy ha hI
  have he := w.frame.hi_eq_mul ha
  have he' : w.frame.offset+w.frame.width+w.frame.paddedRight=w.frame.endCopy*a.length := by omega
  rw [he',Nat.mul_mod_left]

/-- Exact spelling of the literal graft over the padded interval. -/
theorem single_spelling (w : GuardedFrame p Y a R base) {u v : List A}
    (ha : 0<a.length) (hu : u.length=base) (hWord : p.yield=u++powerWord a R++v)
    (alt : Parse G Y) :
    (w.frame.site.context.plug alt).yield =
      p.yield.take w.lo++paddedReplacement w.frame alt++p.yield.drop w.hi := by
  rw [w.frame.replay_spelling hu hWord]
  have hL : w.lo+a.length=w.frame.lo := by
    have h := w.leftGuard
    unfold lo FramedSite.lo
    omega
  have hPre : p.yield.take w.frame.lo=p.yield.take w.lo++a := by
    rw [←hL,List.take_add]
    exact congrArg (p.yield.take w.lo++·) (w.left_copy ha hu hWord)
  have hPost : p.yield.drop w.frame.hi=a++p.yield.drop w.hi := by
    calc
      _ = slice p.yield w.frame.hi a.length ++ (p.yield.drop w.frame.hi).drop a.length := by
        rw [slice,List.take_append_drop]
      _ = _ := by rw [w.right_copy ha hu hWord,List.drop_drop]; rfl
  rw [hPre,hPost,paddedReplacement]
  simp only [List.append_assoc]

end GuardedFrame
end P13.OneHole
