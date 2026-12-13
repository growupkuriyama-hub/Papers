import P13.DiagonalCollect
import P13.DiagonalSpacing
import P13.ExchangeAC

/-! Literal spelling of one batch extension: when a site has
just been installed, finish the minimum-distance padding with
old copies, not with a new grammar edit. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

theorem guard_end_with_old_copies (a : PosWord A) (z : Word A)
    {pre post : List A} {R : ℕ}
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (g : GuardedFrame p Y a.val.toList R pre.length) (alt : Parse G Y)
    (hz : paddedReplacement g.frame alt=z.toList)
    {i w d : ℕ} (hw : w≤d) (hFit : i+d≤R)
    (_hL : g.lo=pre.length+i*a.val.length) (hR : g.hi=pre.length+(i+w)*a.val.length) :
    ∃ e : ParseChange p g.lo (pre.length+(i+d)*a.val.length),
      FreeMonoid.ofList e.factor=z*a.val^(d-w) := by
  have ha : 0<a.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let r := pre.length+(i+d)*a.val.length
  have hEnd : g.hi≤r := by
    rw [hR]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left hw _)) _
  let old := ParseChange.unchanged p g.hi r
  have hOld : old.factor=powerWord a.val.toList (d-w) := by
    change (ParseChange.unchanged p g.hi r).factor=_
    rw [hR]
    have hh := unchanged_aligned_power p pre a.val.toList post R (i+w) (d-w) hWord (by omega)
    rwa [show i+w+(d-w)=i+d by omega] at hh
  let c := g.changeAt alt
  have hLo : g.lo≤g.hi := (g.lo_lt_hi ha).le
  let all := c.append old hLo hEnd
  refine ⟨all,?_⟩
  simp only [all,c,ParseChange.factor_append,g.changeAt_factor alt ha rfl hWord,hOld,hz,
    FreeMonoid.ofList_append,powerWord_ofList,FreeMonoid.ofList_toList]

theorem extend_between_guards (a : PosWord A) (z : Word A) {pre post : List A} {R : ℕ}
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (g : GuardedFrame p Y a.val.toList R pre.length) (alt : Parse G Y)
    (hz : paddedReplacement g.frame alt=z.toList)
    {i j w d lo : ℕ} (hw : w≤d) (hGap : i+d≤j) (hFit : j+d≤R)
    (hL : g.lo=pre.length+j*a.val.length) (hR : g.hi=pre.length+(j+w)*a.val.length)
    (hLo : lo≤pre.length+(i+d)*a.val.length)
    (curr : ParseChange p lo (pre.length+(i+d)*a.val.length)) :
    ∃ e : ParseChange p lo (pre.length+(j+d)*a.val.length),
      FreeMonoid.ofList e.factor=FreeMonoid.ofList curr.factor*a.val^(j-i-d)*(z*a.val^(d-w)) := by
  obtain ⟨c,hc⟩ := guard_end_with_old_copies a z hWord g alt hz hw hFit hL hR
  let mid := ParseChange.unchanged p (pre.length+(i+d)*a.val.length) g.lo
  have hMid : mid.factor=powerWord a.val.toList (j-i-d) := by
    have he : i+d+(j-i-d)=j := by omega
    have hh := unchanged_aligned_power p pre a.val.toList post R (i+d) (j-i-d) hWord (by omega)
    rw [he] at hh
    change (ParseChange.unchanged p (pre.length+(i+d)*a.val.length) g.lo).factor=_
    rw [hL]
    exact hh
  have hOrder : pre.length+(i+d)*a.val.length≤g.lo := by
    rw [hL]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hGap) _
  have hEnd : g.lo≤pre.length+(j+d)*a.val.length := by
    rw [hL]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  refine ⟨(curr.append mid hLo hOrder).append c (hLo.trans hOrder) hEnd,?_⟩
  simp only [ParseChange.factor_append,FreeMonoid.ofList_append,hMid,powerWord_ofList,FreeMonoid.ofList_toList,hc]

end P13.OneHole
