import P11.LocalPeriodAdjacentGap

/-! The exact stored gap between adjacent aligned sites is a whole
power of the original period word. Bounds on the changed gap are
provided separately by the parse plan. -/

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

theorem aligned_gap_word (v w : FramedSite p Y a copies base)
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (ha : 0<a.length) (h : v.hi≤w.lo) :
    slice p.yield v.hi (w.lo-v.hi) = powerWord a ((w.lo-v.hi)/a.length) := by
  let i := v.offset+v.width+v.paddedRight
  let j := w.offset-w.paddedLeft
  have h₁ : v.hi=base+i := by unfold FramedSite.hi i; omega
  have h₂ : w.lo=base+j := rfl
  have h₃ : j≤(powerWord a copies).length := by
    have hw := w.insideRight
    change w.offset+w.width+w.paddedRight≤(powerWord a copies).length at hw
    unfold j
    omega
  have hin : i≤j := by rw [h₁,h₂] at h; omega
  have hd : w.lo-v.hi=j-i := by rw [h₁,h₂]; omega
  have hAbs : v.hi=pre.length+i := by rw [hb,h₁]
  have hdvdI : a.length∣i := dvd_right_rounded ha _
  have hdvdJ : a.length∣j := dvd_left_rounded _ _
  rw [hp,hd,hAbs,slice_middle pre _ _ (by omega : i+(j-i)≤(powerWord a copies).length)]
  exact aligned_slice a ha hdvdI (Nat.dvd_sub hdvdJ hdvdI) (by omega)

/-- In a gap supplied by two boundary markers, the source gap has
the canonical pure spelling and the replacement gap is short. -/
theorem actual_pure_gap_between_sites {T : ℕ} (short : ShortChoice G T) {m : Mark G p}
    {pre post : List (FramedSite p Y a copies base)} {v w : FramedSite p Y a copies base}
    {l r : List A} (hb : l.length=base) (hp : p.yield=l++powerWord a copies++r)
    (ha : 0<a.length)
    (hdis : (pre++v::w::post).Pairwise (fun i j => i.hi≤j.lo))
    (hcover : ∀ z ∈ m.locations 0, ∃ i ∈ pre++v::w::post, i.lo≤z.1 ∧ z.1+z.width ≤ i.hi)
    {x y : Located G} (hx : x∈m.locations 0) (hy : y∈m.locations 0)
    (hxEnd : x.1+x.width=v.hi) (hyStart : y.1=w.lo) :
    ∃ earlier later gap,
      (m.compile short).layout.middle=earlier++(gap,y.2)::later ∧
      Layout.oldGap gap=powerWord a ((w.lo-v.hi)/a.length) ∧
      (Layout.gapWord gap true).length≤2*p.height*T := by
  obtain ⟨u,z,g,hg,hOld,hNew⟩ := actual_gap_between_sites short hdis hcover hx hy hxEnd hyStart
  have h₀ := (List.pairwise_append.mp hdis).2.1
  have hvw : v.hi≤w.lo := (List.pairwise_cons.mp h₀).1 _ List.mem_cons_self
  exact ⟨u,z,g,hg,hOld.trans (aligned_gap_word v w hb hp ha hvw),hNew⟩


theorem aligned_span_width (v : FramedSite p Y a copies base) :
    v.hi-v.lo = v.paddedLeft+v.width+v.paddedRight := by
  have hl := v.raw_start_eq
  have hr := v.raw_end_eq
  change v.startRaw+v.width+v.paddedRight=v.hi at hr
  omega

theorem equal_aligned_widths (v w : FramedSite p Y a copies base)
    (hwidth : v.width=w.width) (hphase : v.offset%a.length=w.offset%a.length) :
    v.hi-v.lo=w.hi-w.lo := by
  have hL : v.paddedLeft=w.paddedLeft := hphase
  have hR : v.paddedRight=w.paddedRight := by
    unfold paddedRight
    rw [hwidth,padRight_same_phase hphase]
  rw [v.aligned_span_width,w.aligned_span_width,hL,hR,hwidth]

end P11.FixedTyping.LocalPeriod.FramedSite
