import P11.CFGScaleGeometry
import P11.SentinelCodeProduct
import P11.CFGSentinelCode

/-! A good occupied scale supplies an actual short literal code.
Its numerical value lands in that scale because the neutral
interval's weight is its physical endpoint distance. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N} [Semigroup S]

namespace SharedSentinels

variable {p : Parse G X} {s : PosWord A →ₙ* S}
variable {K : MinimalIdeal S} {e : S} {P U : ℕ}

noncomputable def anchorGroupSize (v : SharedSentinels p (extendTyping s) K e P U) : ℕ :=
  letI := Corner.monoid v.type v.type_idempotent
  Nat.card (Corner v.type)ˣ

/-- Make the code at one good level. The word is constructed from
the retained derivation by the group-neutral shortening lemma. -/
theorem exists_scale_code [Finite S]
    (v : SharedSentinels p (extendTyping s) K e P U)
    {a : A} (hp : p.Pure a) (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S))
    (hsub : PositiveWordSubst G.lang s)
    {T : ℕ} (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    {d₀ : ℕ} (hb : v.pureLength≤d₀)
    (hmin : ∀ D ∈ distances v.starts, d₀≤D)
    (hd₀ : distanceGcd (distances v.starts) ∣ d₀)
    (hcomm : WordDist G.lang
      (ofList v.literal*(FreeMonoid.of a)^distanceGcd (distances v.starts))
      ((FreeMonoid.of a)^distanceGcd (distances v.starts)*ofList v.literal))
    (hcollapse : WordDist G.lang
      (ofList v.literal*(FreeMonoid.of a)^(d₀-v.pureLength)*ofList v.literal)
      (ofList v.literal*(FreeMonoid.of a)^d₀))
    {B i : ℕ} (hB : 0<B) (hg : Grid.Good B v.anchorGroupSize v.starts.toFinset i) :
    ∃ z : CodePiece (FreeMonoid A), z.code=true ∧
      z.Valid G.lang (FreeMonoid.of a) (ofList v.literal*(FreeMonoid.of a)^(d₀-v.pureLength))
        (distanceGcd (distances v.starts)) d₀ ∧
      B^i+d₀≤z.value ∧ z.value<B^(i+1)+d₀ ∧
      0 < z.word.length ∧
      z.word.length ≤ (v.anchorGroupSize+2)*v.literal.length +
        (v.anchorGroupSize+1)*(2*p.height*T) + (d₀-v.pureLength) := by
  let d := distanceGcd (distances v.starts)
  let g := d₀-v.pureLength
  let h := v.anchorGroupSize
  let a₀ := FreeMonoid.of a
  let Ω := ofList v.literal
  obtain ⟨m,hm,hkeep,hband⟩ := v.good_mark_subset hB hg
  let plan := m.compile short
  let w := plan.layout
  have hanchors : w.anchors=m.selected := m.compile_selected short
  have hone (x : Slot G) (hx : x ∈ w.anchors) :
      x.2.before.yield.length=v.pureLength ∧ x.2.after.yield=v.literal := by
    rw [hanchors, ← m.locations_selected 0] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    apply (v.same_choices y.2 ?_).2
    rw [← v.mark.locations_selected 0]
    exact List.mem_map.mpr ⟨y,hkeep y hy,rfl⟩
  have hwidth (x : Slot G) (hx : x ∈ w.anchors) : Layout.SlotWidth x=v.pureLength := (hone x hx).1
  have hΩ : ofList (w.first.word true)=Ω :=
    congrArg ofList (hone w.first (by simp [Layout.anchors])).2
  have hseeds : ∀ x ∈ w.middle, ofList (x.2.word true)=Ω := by
    intro x hx
    exact congrArg ofList (hone x.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))).2
  have hcount : w.middle.length+1=h+2 := by
    have hl := congrArg List.length hanchors
    simpa only [Layout.anchors,List.length_cons,List.length_map,hm] using hl
  have hwloc : w.locations 0=m.locations 0 := m.compile_locations short 0
  have hs : ∀ x ∈ (w.locations 0).map Prod.fst, x ∈ v.starts := by
    intro x hx
    rw [hwloc] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨y,hkeep y hy,rfl⟩
  have hprec : ((w.locations 0).map Prod.fst).Pairwise (· < ·) := by rw [hwloc]; exact m.locations_strict 0
  have hdist := distances_of_strict_subset hprec (v.mark.locations_strict 0) hs
  have hword : AllA a (w.seedWord (fun _ => false) 0) := by
    rw [← plan.replaySeeds_yield, plan.replaySeeds_all_old,m.compile_original]
    exact hp
  have hpure (x : Layout.Frame G) (hx : x ∈ w.middle) :
      Layout.gap x false = a₀^(Layout.gap x false).length ∧ g≤(Layout.gap x false).length ∧
        d ∣ (Layout.gap x false).length-g := by
    have h₀ := hdist _ (w.gap_weight_mem _ hwidth hx)
    have hle := hmin _ h₀
    have hd := distanceGcd_dvd h₀
    change d ∣ (Layout.oldGap x.1).length+v.pureLength at hd
    have he : (Layout.oldGap x.1).length+v.pureLength-d₀ = (Layout.oldGap x.1).length-g := by
      dsimp only [g]; omega
    refine ⟨allA_power ((w.seedGap_pure hword).2.2 x hx),?_ ,?_⟩
    · change g≤(Layout.oldGap x.1).length
      dsimp only [g]
      omega
    · change d ∣ (Layout.oldGap x.1).length-g
      rw [← he]
      exact Nat.dvd_sub hd hd₀
  have hsum : g+v.pureLength=d₀ := Nat.sub_add_cancel hb
  have hmin' : WordDist G.lang (Ω*a₀^g*Ω) (Ω*a₀^(g+v.pureLength)) := by
    rw [hsum]
    exact hcollapse
  have hΩpos : 0 < Ω.length := by
    rw [← hΩ]
    change 0 < (w.first.2.choose true).yield.length
    exact List.length_pos_iff_ne_nil.mpr (w.first.2.choose true).yield_ne_nil
  obtain ⟨i₀,j₀,word,hij,hj,hpos,hl,hw⟩ := m.exists_short_code short c hy K
    v.type_idempotent v.type_minimal v.absorbs_right s hsub a₀ Ω ha v.evaluated
    hΩpos hΩ hseeds (show h≤w.middle.length by omega) hcomm hmin' (by rwa [hsum]) hpure
  change j₀≤w.middle.length at hj
  let D := (((w.middle.take j₀).drop i₀).map (fun x => (Layout.oldGap x.1).length+v.pureLength)).sum
  have hD : D ∈ distances ((w.locations 0).map Prod.fst) := w.interval_weight_mem _ _ _ hwidth hij hj
  have hband' : B^i≤D ∧ D<B^(i+1) := hband D (hwloc ▸ hD)
  have hdD : d ∣ D := distanceGcd_dvd (hdist _ hD)
  have hl' : word.length ≤ (h+2)*v.literal.length + (h+1)*(2*p.height*T)+g := by
    have hh₁ : j₀-i₀+1≤h+2 := by omega
    have hh₂ : j₀-i₀≤h+1 := by omega
    have haLen : a₀.length=1 := FreeMonoid.length_of _
    simp only [Ω,haLen,Nat.one_mul] at hl
    exact hl.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hh₁)
      (Nat.mul_le_mul_right _ hh₂)) _)
  let out : CodePiece (FreeMonoid A) := ⟨word,D+d₀,true⟩
  refine ⟨out,rfl,⟨Nat.dvd_add hdD hd₀,fun _ => by dsimp [out]; omega,?_⟩,
    by dsimp [out]; omega,by dsimp [out]; omega,hpos,hl'⟩
  simpa only [out,normalPart,if_pos rfl,Nat.add_sub_cancel,D,Layout.gap,Layout.oldGap] using hw

/-- Uniform wording of the occupied-scale code-family step, with
its common d₀ obtained from actual start positions. -/
theorem exists_codes_at_good_scales [Finite S]
    (v : SharedSentinels p (extendTyping s) K e P U)
    {a : A} (hp : p.Pure a) (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S))
    (hsub : PositiveWordSubst G.lang s)
    {T : ℕ} (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    {B : ℕ} (hB : 0<B) :
    ∃ d₀, d₀ ∈ distances v.starts ∧ 0<d₀ ∧ d₀<2*P ∧
      ∀ i, Grid.Good B v.anchorGroupSize v.starts.toFinset i →
        ∃ z : CodePiece (FreeMonoid A), z.code=true ∧
          z.Valid G.lang (FreeMonoid.of a) (ofList v.literal*(FreeMonoid.of a)^(d₀-v.pureLength))
            (distanceGcd (distances v.starts)) d₀ ∧
          B^i+d₀≤z.value ∧ z.value<B^(i+1)+d₀ ∧
          0 < z.word.length ∧
          z.word.length ≤ (v.anchorGroupSize+2)*v.literal.length +
            (v.anchorGroupSize+1)*(2*p.height*T) + (d₀-v.pureLength) := by
  obtain ⟨d₀,hm,h₀,hP,hb,hall,_,hcomm,hgap,_⟩ :=
    v.spacing_witnesses hp ha (wordSubst_extendTyping hsub) short c hy
  exact ⟨d₀,hm,h₀,hP,fun _ hg => v.exists_scale_code hp ha hsub short c hy hb
    (fun D hD => (hall D hD).1) (hall d₀ hm).2 hcomm.1 hgap hB hg⟩

end SharedSentinels
end P11.FixedTyping.BinaryCFG
