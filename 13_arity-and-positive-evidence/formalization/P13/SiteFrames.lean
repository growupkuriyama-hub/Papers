import P13.PaddedSiteSelection
import P13.GuardedFrame

namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N}
variable {p : Parse G X} {a : List A} {R base J : ℕ}

private theorem cast_batch_start {Y Z : N} (w : BatchSite p Y) (h : Y=Z) :
    (h ▸ w : BatchSite p Z).context.prefixWord.length=w.context.prefixWord.length := by
  cases h
  rfl

private theorem cast_batch_width {Y Z : N} (w : BatchSite p Y) (h : Y=Z) :
    (h ▸ w : BatchSite p Z).before.yield.length=w.before.yield.length := by
  cases h
  rfl

/-- Equip a selected wide branch with its original selfsame
protected frames, keeping label, start, width and both padded
endpoints. Extra copies are not new grammar productions. -/
theorem WideFork.guarded (w : WideFork p J) (hY : w.label=Y)
    (ha : 0<a.length) (hbase : base≤w.start)
    (hLeft : 2*a.length≤w.start-base) (hRight : w.stop-base+2*a.length≤R*a.length) :
    ∃ g : GuardedFrame p Y a R base,
      g.frame.offset=w.start-base ∧ g.frame.width=w.width ∧
      g.lo=base+w.lotLo base a.length ∧ g.hi=base+w.lotHi base a.length := by
  let raw : BatchSite p w.label := ⟨w.focus,w.ctx,w.original⟩
  let site : BatchSite p Y := hY ▸ raw
  have hs : site.context.prefixWord.length=w.start := cast_batch_start raw hY
  have hw : site.before.yield.length=w.width := cast_batch_width raw hY
  have he : w.start-base+w.width=w.stop-base := by unfold WideFork.stop; omega
  have hPad : padRight a.length (w.stop-base)<a.length := Nat.mod_lt _ ha
  have hR' : w.start-base+w.width+padRight a.length (w.start-base+w.width)+a.length≤R*a.length := by
    rw [he]
    omega
  let F : FramedSite p Y a R base := ⟨site,hs.symm ▸ hbase,by
    simp only [hs,hw,powerWord_length]
    omega⟩
  have hfo : F.offset=w.start-base := by simp only [FramedSite.offset,F,hs]
  have hfw : F.width=w.width := by simp only [FramedSite.width,F,hw]
  have hL' : a.length≤F.offset-F.paddedLeft := by
    unfold FramedSite.paddedLeft
    rw [hfo]
    have hmod := Nat.mod_lt (w.start-base) ha
    omega
  have hG : F.offset+F.width+F.paddedRight+a.length≤R*a.length := by
    simpa only [FramedSite.paddedRight,hfo,hfw] using hR'
  let g : GuardedFrame p Y a R base := ⟨F,hL',hG⟩
  refine ⟨g,hfo,hfw,?_,?_⟩
  · simp only [g,GuardedFrame.lo,FramedSite.lo,FramedSite.paddedLeft,hfo,WideFork.lotLo,siteLo]
    simp only [FramedSite.paddedLeft,hfo] at hL'
    omega
  · simp only [g,GuardedFrame.hi,FramedSite.hi,FramedSite.paddedRight,hfo,hfw,WideFork.lotHi,siteHi,←he]
    omega

end P13.OneHole
