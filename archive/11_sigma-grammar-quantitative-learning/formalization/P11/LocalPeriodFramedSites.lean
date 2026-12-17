import P11.LocalPeriodCellType
import P11.CFGIntervalLots

/-! Translate identical shortened subderivations back to aligned
literal intervals. The two edge fragments belong to the ambient
derivation, not to the parsed replacement. -/

namespace P11.FixedTyping.LocalPeriod

variable {A : Type*}

private theorem slice_append_left {a b : List A} {i k : ℕ} (h : i+k≤a.length) :
    slice (a++b) i k=slice a i k := by
  unfold slice
  rw [List.drop_append_of_le_length (by omega : i≤a.length)]
  exact List.take_append_of_le_length (by simp only [List.length_drop]; omega)

theorem slice_middle (pre body suffix : List A) {i k : ℕ} (h : i+k≤body.length) :
    slice (pre++body++suffix) (pre.length+i) k = slice body i k := by
  have hd : (pre++body++suffix).drop (pre.length+i)=(body++suffix).drop i := by
    rw [List.append_assoc,← List.drop_drop,List.drop_left]
  change ((pre++body++suffix).drop (pre.length+i)).take k = slice body i k
  rw [hd]
  exact slice_append_left h

/-- The literal result when the same site is viewed through arbitrary
additional left and right padding. No padding itself is rewritten. -/
theorem splice_with_frames (pre old post alt : List A) {l r : ℕ} (hl : l≤pre.length) :
    pre++alt++post =
      (pre++old++post).take (pre.length-l) ++
      (slice (pre++old++post) (pre.length-l) l ++ alt ++
        slice (pre++old++post) (pre.length+old.length) r) ++
      (pre++old++post).drop (pre.length+old.length+r) := by
  have h₁ : (pre++old++post).take (pre.length-l)=pre.take (pre.length-l) := by
    rw [List.append_assoc,List.take_append_of_le_length (Nat.sub_le _ _)]
  have h₂ : slice (pre++old++post) (pre.length-l) l = pre.drop (pre.length-l) := by
    rw [List.append_assoc,slice_append_left (by omega : pre.length-l+l≤pre.length)]
    unfold slice
    apply List.take_of_length_le
    simp only [List.length_drop]
    omega
  have hraw : (pre++old++post).drop (pre.length+old.length)=post := by
    rw [← List.length_append,List.drop_left]
  have h₃ : slice (pre++old++post) (pre.length+old.length) r=post.take r := by
    rw [slice,hraw]
  have h₄ : (pre++old++post).drop (pre.length+old.length+r)=post.drop r := by
    rw [← List.drop_drop,hraw]
  rw [h₁,h₂,h₃,h₄]
  simp only [← List.append_assoc,List.take_append_drop]
  rw [List.append_assoc (pre++alt),List.take_append_drop]

open BinaryCFG

variable {N M : Type*} {G : BinaryCFG N A} {X Y : N}
variable {p : Parse G X} {a : List A} {copies base : ℕ}

/-- A true subtree whose rounded span is inside the specified copy
window. Its absolute offset comes from its original reaching context. -/
structure FramedSite (p : Parse G X) (Y : N) (a : List A) (copies base : ℕ) where
  site : BatchSite p Y
  insideLeft : base≤site.context.prefixWord.length
  insideRight : let off := site.context.prefixWord.length-base
    let e := off+site.before.yield.length
    e+padRight a.length e≤(powerWord a copies).length

namespace FramedSite

def offset (v : FramedSite p Y a copies base) : ℕ := v.site.context.prefixWord.length-base

def width (v : FramedSite p Y a copies base) : ℕ := v.site.before.yield.length

def paddedLeft (v : FramedSite p Y a copies base) : ℕ := v.offset%a.length

def paddedRight (v : FramedSite p Y a copies base) : ℕ :=
  padRight a.length (v.offset+v.width)

def lo (v : FramedSite p Y a copies base) : ℕ := base+(v.offset-v.paddedLeft)

def hi (v : FramedSite p Y a copies base) : ℕ :=
  base+v.offset+v.width+v.paddedRight

def replacement (v : FramedSite p Y a copies base) (alt : Parse G Y) : List A :=
  slice (powerWord a copies) (v.offset-v.paddedLeft) v.paddedLeft ++ alt.yield ++
    slice (powerWord a copies) (v.offset+v.width) v.paddedRight

theorem replacement_eq [Monoid M] (v w : FramedSite p Y a copies base)
    (s : FreeMonoid A →* M) (hP : p.typedShortest s)
    (htype : s (FreeMonoid.ofList v.site.before.yield)=s (FreeMonoid.ofList w.site.before.yield))
    (hphase : v.offset%a.length=w.offset%a.length) (alt : Parse G Y) :
    v.replacement alt=w.replacement alt := by
  have hw : v.width=w.width := v.site.width_eq_of_typed_key s hP w.site htype
  have hvR := v.insideRight
  have hwR := w.insideRight
  change v.offset+v.width+v.paddedRight≤(powerWord a copies).length at hvR
  change w.offset+w.width+w.paddedRight≤(powerWord a copies).length at hwR
  have hvR' := hvR
  rw [powerWord_length] at hvR'
  have hvb : v.offset+v.width+padRight a.length (v.offset+v.width)≤copies*a.length := hvR'
  have hwb : w.offset+v.width+padRight a.length (w.offset+v.width)≤copies*a.length := by
    rw [hw]
    simpa only [powerWord_length] using hwR
  obtain ⟨h₁,h₂⟩ := equal_period_frames a hphase hvb hwb
  unfold replacement
  change slice (powerWord a copies) (v.offset-v.offset%a.length) (v.offset%a.length) ++ alt.yield ++
      slice (powerWord a copies) (v.offset+v.width) (padRight a.length (v.offset+v.width)) =
    slice (powerWord a copies) (w.offset-w.offset%a.length) (w.offset%a.length) ++ alt.yield ++
      slice (powerWord a copies) (w.offset+w.width) (padRight a.length (w.offset+w.width))
  rw [← hw,h₁,h₂]

/-- Replay at a framed site changes only its one aligned interval.
This identifies the certified syntax-level replay with the literal
factor operation used in the distribution argument. -/
theorem replay_spelling (v : FramedSite p Y a copies base) {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (alt : Parse G Y) :
    (v.site.context.plug alt).yield =
      p.yield.take v.lo ++ v.replacement alt ++ p.yield.drop v.hi := by
  have hf : base+v.offset=v.site.context.prefixWord.length :=
    Nat.add_sub_of_le v.insideLeft
  have hh : v.paddedLeft≤v.offset := Nat.mod_le _ _
  have hleft : v.paddedLeft≤v.site.context.prefixWord.length := by omega
  have hvR := v.insideRight
  change v.offset+v.width+v.paddedRight≤(powerWord a copies).length at hvR
  have hh₁ : v.lo=v.site.context.prefixWord.length-v.paddedLeft := by
    unfold lo; omega
  have hh₂ : v.hi=v.site.context.prefixWord.length+v.site.before.yield.length+v.paddedRight := by
    unfold hi width; omega
  have ho := v.site.context.plug_yield v.site.before
  rw [v.site.original] at ho
  have hs := splice_with_frames v.site.context.prefixWord v.site.before.yield
    v.site.context.suffixWord alt.yield (r:=v.paddedRight) hleft
  rw [← ho,← hh₁,← hh₂] at hs
  rw [v.site.context.plug_yield, hs]
  congr 2
  · unfold replacement
    have hp₁ : slice p.yield v.lo v.paddedLeft =
        slice (powerWord a copies) (v.offset-v.paddedLeft) v.paddedLeft := by
      have hc : v.lo=pre.length+(v.offset-v.paddedLeft) := by rw [hb]; rfl
      rw [hp,hc]
      exact slice_middle _ _ _ (by omega)
    have hp₂ : slice p.yield (v.site.context.prefixWord.length+v.site.before.yield.length) v.paddedRight =
        slice (powerWord a copies) (v.offset+v.width) v.paddedRight := by
      have hc : v.site.context.prefixWord.length+v.site.before.yield.length =
          pre.length+(v.offset+v.width) := by
        simp only [hb,width]
        omega
      rw [hp,hc]
      exact slice_middle _ _ _ hvR
    rw [hp₁,hp₂]

end FramedSite

theorem exists_framed_in_lot {T J lower upper : ℕ} (short : ShortChoice G T)
    (p : Parse G X) (a pre post : List A) (copies : ℕ)
    (hp : p.yield=pre++powerWord a copies++post) (ha : 0<a.length)
    (hl : lower%a.length=0) (hu : upper%a.length=0)
    (hub : upper≤(powerWord a copies).length)
    (hJ : 0<J) (hlong : (2*p.height+1)*J < upper-lower) :
    ∃ (Y : N) (v : FramedSite p Y a copies pre.length),
      pre.length+lower≤v.lo ∧ v.hi≤pre.length+upper ∧
      J<v.width ∧ v.width≤2*J := by
  have hpLen := congrArg List.length hp
  simp only [List.length_append] at hpLen
  have hr : pre.length+upper≤0+p.yield.length := by omega
  have hlr : pre.length+lower≤pre.length+upper := by omega
  obtain ⟨Y,q,c,hqc,hl₀,hu₀,hq,hq'⟩ := CutFrontier.exists_band_in_lot
    short p (by omega : 0≤pre.length+lower) hlr hr hJ (by omega)
  have hpre : pre.length≤c.prefixWord.length := by omega
  let start := c.prefixWord.length-pre.length
  have h₁ : lower≤start := by dsimp only [start]; omega
  have h₂ : start+q.yield.length≤upper := by dsimp only [start]; omega
  obtain ⟨h₁',h₂'⟩ := extend_in_aligned_lot ha hl hu h₁ h₂
  let v : FramedSite p Y a copies pre.length := ⟨⟨q,c,hqc⟩,hpre,h₂'.trans hub⟩
  refine ⟨Y,v,?_,?_,hq,hq'⟩
  · exact Nat.add_le_add_left h₁' pre.length
  · change pre.length+start+q.yield.length+padRight a.length (start+q.yield.length) ≤ pre.length+upper
    omega

end P11.FixedTyping.LocalPeriod
