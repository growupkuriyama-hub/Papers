import P13.DiagonalGuardedInstall

/-! Shortness of the common protected word compares exactly
with the original width of the padded site, including both
guard copies and both partial rounding fragments. -/
namespace P13.OneHole

open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod
variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

theorem GuardedFrame.padded_shorter {a : List A} {pre post : List A} {R : ℕ}
    (g : GuardedFrame p Y a R pre.length) (ha : 0<a.length)
    (hWord : p.yield=pre++powerWord a R++post) (alt : Parse G Y)
    (hShort : alt.yield.length<g.frame.site.before.yield.length) :
    (paddedReplacement g.frame alt).length<g.hi-g.lo := by
  have hBefore := g.single_spelling ha rfl hWord g.frame.site.before
  rw [g.frame.site.original] at hBefore
  have hLen := congrArg List.length hBefore
  have hR : g.hi≤p.yield.length := by
    have hh := g.rightGuard
    simp only [GuardedFrame.hi,FramedSite.hi,hWord,List.length_append,powerWord_length]
    omega
  have hL : g.lo≤p.yield.length := (g.lo_lt_hi ha).le.trans hR
  simp only [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left hL] at hLen
  have hOld : (paddedReplacement g.frame g.frame.site.before).length=g.hi-g.lo := by omega
  have hGrow : (paddedReplacement g.frame alt).length<
      (paddedReplacement g.frame g.frame.site.before).length := by
    simp only [paddedReplacement,FramedSite.replacement,List.length_append]
    omega
  rwa [hOld] at hGrow

end P13.OneHole
