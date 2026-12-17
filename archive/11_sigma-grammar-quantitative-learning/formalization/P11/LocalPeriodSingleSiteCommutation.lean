import P11.LocalPeriodPureGapWords
import P11.LocalPeriodDistanceCodes
import P11.CFGAcceptingEnvelope

/-! Actual common contexts for the left and right single-site
installations. The outside cuts coincide even though the two
inside edits occur at different positions. -/

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

private theorem source_slice_aligned {pre post : List A} (hb : pre.length=base)
    (hp : p.yield=pre++powerWord a copies++post) (ha : 0<a.length)
    {i j : ℕ} (h₁ : i≤j) (h₂ : j≤(powerWord a copies).length)
    (hI : a.length∣i) (hJ : a.length∣j) :
    slice p.yield (base+i) (j-i)=powerWord a ((j-i)/a.length) := by
  have hM := slice_middle pre (powerWord a copies) post (i:=i) (k:=j-i) (by omega)
  rw [← hp,hb] at hM
  exact hM.trans (aligned_slice a ha hI (Nat.dvd_sub hJ hI) (by omega))

/-- Changing just the first or just the second of two disjoint
equal-width aligned sites yields words that share an actual
accepting context. -/
theorem single_installations_share_context
    (v w : FramedSite p Y a copies base) (alt : Parse G Y) {psi : List A}
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (env : AcceptingEnvelope G X) (ha : 0<a.length)
    (hdis : v.hi≤w.lo) (hwid : v.hi-v.lo=w.hi-w.lo)
    (hv : v.replacement alt=psi) (hw : w.replacement alt=psi) :
    let d := (w.lo-v.lo)/a.length
    CommonContext G.lang (ofList psi*ofList (powerWord a d)) (ofList (powerWord a d)*ofList psi) := by
  let vL := v.offset-v.paddedLeft
  let wL := w.offset-w.paddedLeft
  let vR := v.offset+v.width+v.paddedRight
  let wR := w.offset+w.width+w.paddedRight
  have hvL : v.lo=base+vL := rfl
  have hwL : w.lo=base+wL := rfl
  have hvR : v.hi=base+vR := by unfold vR FramedSite.hi; omega
  have hwR : w.hi=base+wR := by unfold wR FramedSite.hi; omega
  have h₁ : vL≤vR := by unfold vL vR; omega
  have h₂ : wL≤wR := by unfold wL wR; omega
  have h₃ : vR≤wL := by omega
  have h₄ : wR≤(powerWord a copies).length := w.insideRight
  have hL := source_slice_aligned hb hp ha (i:=vL) (j:=wL) (by omega) (by omega)
    (dvd_left_rounded _ _) (dvd_left_rounded _ _)
  have hR := source_slice_aligned hb hp ha (i:=vR) (j:=wR) (by omega) h₄
    (dvd_right_rounded ha _) (dvd_right_rounded ha _)
  have hlEq : wL-vL=w.lo-v.lo := by omega
  have hrEq : wR-vR=w.lo-v.lo := by omega
  have hDiff : w.hi-v.hi=w.lo-v.lo := by omega
  rw [← hvL,hlEq] at hL
  rw [← hvR,hrEq] at hR
  have hTake := List.take_add (l:=p.yield) (i:=v.lo) (j:=w.lo-v.lo)
  rw [show v.lo+(w.lo-v.lo)=w.lo by omega] at hTake
  change p.yield.take w.lo=p.yield.take v.lo++slice p.yield v.lo (w.lo-v.lo) at hTake
  rw [hL] at hTake
  have hDrop := List.take_append_drop (w.hi-v.hi) (p.yield.drop v.hi)
  rw [List.drop_drop,show v.hi+(w.hi-v.hi)=w.hi by omega] at hDrop
  change slice p.yield v.hi (w.hi-v.hi)++p.yield.drop w.hi=p.yield.drop v.hi at hDrop
  rw [hDiff,hR] at hDrop
  dsimp only
  refine ⟨ofList (env.left++p.yield.take v.lo),ofList (p.yield.drop w.hi++env.right),?_,?_⟩
  · have hV := env.accepts (v.site.context.plug alt)
    rw [v.replay_spelling hb hp alt,hv,←hDrop] at hV
    simpa only [ofList_append,mul_assoc] using hV
  · have hW := env.accepts (w.site.context.plug alt)
    rw [w.replay_spelling hb hp alt,hw,hTake] at hW
    simpa only [ofList_append,mul_assoc] using hW

end P11.FixedTyping.LocalPeriod.FramedSite
