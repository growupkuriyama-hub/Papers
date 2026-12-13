import P11.CFGCertifiedRegions
import P11.LocalPeriodSingleSiteCommutation

/-! Aligned replacements now carry a concrete recipe. The copied
fringes are never shortened. Surrounding intervals can be prepared
separately and joined at the actual cuts in the original parse. -/

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG BinaryCFG.CutFrontier FreeMonoid

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

theorem lo_le_raw (v : FramedSite p Y a copies base) : v.lo≤v.startRaw := by
  have h := v.raw_start_eq
  omega

theorem raw_le_end (v : FramedSite p Y a copies base) : v.startRaw≤v.endRaw :=
  Nat.le_add_right _ _

theorem end_le_hi (v : FramedSite p Y a copies base) : v.endRaw≤v.hi := by
  have h := v.raw_end_eq
  omega

theorem aligned_le (v : FramedSite p Y a copies base) : v.lo≤v.hi :=
  v.lo_le_raw.trans (v.raw_le_end.trans v.end_le_hi)

theorem aligned_cuts (v : FramedSite p Y a copies base) (ha : 0<a.length) :
    a.length∣(v.lo-base) ∧ a.length∣(v.hi-base) := by
  have h₁ : v.lo-base=v.offset-v.paddedLeft := by simp [lo]
  have h₂ : v.hi-base=v.offset+v.width+v.paddedRight := by unfold hi; omega
  rw [h₁,h₂]
  exact ⟨dvd_left_rounded _ _,dvd_right_rounded ha _⟩

theorem raw_fringes (v : FramedSite p Y a copies base)
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (alt : Parse G Y) :
    slice p.yield v.lo (v.startRaw-v.lo) ++ alt.yield ++
      slice p.yield v.endRaw (v.hi-v.endRaw)=v.replacement alt := by
  have hs := v.raw_start_eq
  have he := v.raw_end_eq
  have hw := v.insideRight
  change v.offset+v.width+v.paddedRight≤(powerWord a copies).length at hw
  have hpL : slice p.yield v.lo (v.startRaw-v.lo)=
      slice (powerWord a copies) (v.offset-v.paddedLeft) v.paddedLeft := by
    have hLo : v.lo=pre.length+(v.offset-v.paddedLeft) := by rw [hb]; rfl
    rw [show v.startRaw-v.lo=v.paddedLeft by omega,hp,hLo]
    exact slice_middle _ _ _ (by
      have hm : v.paddedLeft≤v.offset := Nat.mod_le _ _
      omega)
  have hpR : slice p.yield v.endRaw (v.hi-v.endRaw)=
      slice (powerWord a copies) (v.offset+v.width) v.paddedRight := by
    have hEnd : v.endRaw=base+(v.offset+v.width) := by
      unfold endRaw startRaw offset width
      have hb := v.insideLeft
      omega
    have hEnd' : v.endRaw=pre.length+(v.offset+v.width) := by rw [hb]; exact hEnd
    rw [show v.hi-v.endRaw=v.paddedRight by omega,hp,hEnd']
    exact slice_middle _ _ _ hw
  rw [hpL,hpR]
  rfl

theorem replacement_recipe {T : ℕ} (short : ShortChoice G T)
    (v : FramedSite p Y a copies base) (alt : Parse G Y)
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post) :
    ∃ r : Recipe p v.lo v.hi, r.word=v.replacement alt := by
  have hr := v.hi_bounded hb hp
  obtain ⟨left,hl,_⟩ := Region.exists_short short p v.lo_le_raw ((v.raw_le_end.trans v.end_le_hi).trans hr)
  obtain ⟨right,hh,_⟩ := Region.exists_short short p v.end_le_hi hr
  let raw : Region p v.startRaw v.endRaw := Region.atSite v.site alt
  refine ⟨.add left false (.add raw true (.add right false (.empty _))),?_⟩
  have hraw : raw.word true=alt.yield := Region.atSite_word _ _ true
  simp only [Recipe.word,List.append_nil,hl,hraw,hh]
  simpa only [List.append_assoc] using v.raw_fringes hb hp alt

/-- Old literal span, with possibly several untouched source sites. -/
theorem aligned_factor (v w : FramedSite p Y a copies base)
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (ha : 0<a.length) (hle : v.hi≤w.hi) :
    slice p.yield v.hi (w.hi-v.hi)=powerWord a ((w.hi-v.hi)/a.length) := by
  let i := v.offset+v.width+v.paddedRight
  let j := w.offset+w.width+w.paddedRight
  have h₁ : v.hi=base+i := by unfold hi i; omega
  have h₂ : w.hi=base+j := by unfold hi j; omega
  have hij : i≤j := by omega
  have hj : j≤(powerWord a copies).length := w.insideRight
  have hd : w.hi-v.hi=j-i := by omega
  have hI : v.hi=pre.length+i := by rw [hb]; exact h₁
  rw [hd,hI,hp,slice_middle _ _ _ (by omega)]
  exact aligned_slice a ha (dvd_right_rounded ha _)
    (Nat.dvd_sub (dvd_right_rounded ha _) (dvd_right_rounded ha _)) (by omega)

theorem recipes_share_context {l r : ℕ} {x y : List A}
    (pre : Recipe p 0 l) (post : Recipe p r p.yield.length)
    (u v : Recipe p l r) (hu : u.word=x) (hv : v.word=y) (env : AcceptingEnvelope G X) :
    CommonContext G.lang (ofList x) (ofList y) := by
  have h₁ := env.accepting_recipe ((pre.run u).run post)
  have h₂ := env.accepting_recipe ((pre.run v).run post)
  refine ⟨ofList (env.left++pre.word),ofList (post.word++env.right),?_,?_⟩
  · simpa only [Recipe.word_run,hu,ofList_append,mul_assoc] using h₁
  · simpa only [Recipe.word_run,hv,ofList_append,mul_assoc] using h₂

/-- Replacing both sites or just the left site gives the literal
common accepting context needed for the collapse identity. -/
theorem both_installations_share_context {T : ℕ} (short : ShortChoice G T)
    (v w : FramedSite p Y a copies base) (alt : Parse G Y) {psi : List A}
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (env : AcceptingEnvelope G X) (ha : 0<a.length) (hdis : v.hi≤w.lo)
    (hwid : v.hi-v.lo=w.hi-w.lo) (hv : v.replacement alt=psi)
    (hw : w.replacement alt=psi) :
    CommonContext G.lang
      (ofList psi*ofList (powerWord a ((w.lo-v.hi)/a.length))*ofList psi)
      (ofList psi*ofList (powerWord a ((w.lo-v.lo)/a.length))) := by
  have hvH := v.hi_bounded hb hp
  have hwH := w.hi_bounded hb hp
  have h₁ := v.aligned_le
  have h₂ := w.aligned_le
  have h₃ : v.hi≤w.hi := hdis.trans h₂
  obtain ⟨l,_,_⟩ := Region.exists_short short p (l:=0) (Nat.zero_le v.lo) (h₁.trans hvH)
  obtain ⟨r,_,_⟩ := Region.exists_short short p (r:=p.yield.length) hwH le_rfl
  obtain ⟨qv,hqv⟩ := v.replacement_recipe short alt hb hp
  obtain ⟨qw,hqw⟩ := w.replacement_recipe short alt hb hp
  obtain ⟨gap,hgap,_⟩ := Region.exists_short short p hdis (h₂.trans hwH)
  obtain ⟨tail,htail,_⟩ := Region.exists_short short p h₃ hwH
  rw [v.aligned_gap_word w hb hp ha hdis] at hgap
  rw [v.aligned_factor w hb hp ha h₃,show w.hi-v.hi=w.lo-v.lo by omega] at htail
  let x := qv.run (.add gap false qw)
  let y := qv.run (.add tail false (.empty _))
  have hx : x.word=psi++powerWord a ((w.lo-v.hi)/a.length)++psi := by
    simp only [x,Recipe.word_run,Recipe.word,hgap,hqv,hv,hqw,hw,List.append_assoc]
  have hy : y.word=psi++powerWord a ((w.lo-v.lo)/a.length) := by
    simp only [y,Recipe.word_run,Recipe.word,hqv,hv,htail,List.append_nil]
  simpa only [ofList_append] using recipes_share_context (.add l false (.empty _))
    (.add r false (.empty _)) x y hx hy env


/-- The two physical witnesses prove the collapse for the padded
replacement itself. The caller may choose the pair at least
distance; the identity is valid for every positive disjoint pair. -/
theorem padded_collapse_at_sites {M : Type*} [Monoid M]
    (s : FreeMonoid A →* M) (hL : WordSubst G.lang s) {T : ℕ} (short : ShortChoice G T)
    (v w : FramedSite p Y a copies base) (alt : Parse G Y) {psi : List A}
    {pre post : List A} (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (env : AcceptingEnvelope G X) (ha : 0<a.length) (hdis : v.hi≤w.lo)
    (hwid : v.hi-v.lo=w.hi-w.lo) (hv : v.replacement alt=psi) (hw : w.replacement alt=psi)
    (hLeft : s (ofList a)*s (ofList psi)=s (ofList psi))
    (hRight : s (ofList psi)*s (ofList a)=s (ofList psi))
    (hId : s (ofList psi)*s (ofList psi)=s (ofList psi)) :
    let d := (w.lo-v.lo)/a.length
    let z := ofList psi*(ofList a)^((w.lo-v.hi)/a.length)
    WordDist G.lang (z*z) ((ofList a)^d*z) := by
  have hOne := single_installations_share_context v w alt hb hp env ha hdis hwid hv hw
  dsimp only at hOne ⊢
  have hBoth := both_installations_share_context short v w alt hb hp env ha hdis hwid hv hw
  simp only [powerWord_ofList] at hOne
  simp only [powerWord_ofList] at hBoth
  have hc := padded_commutation hL hLeft hRight hOne ((w.lo-v.hi)/a.length)
  exact padded_collapse hL hRight hId _ _ hBoth hc

end P11.FixedTyping.LocalPeriod.FramedSite
