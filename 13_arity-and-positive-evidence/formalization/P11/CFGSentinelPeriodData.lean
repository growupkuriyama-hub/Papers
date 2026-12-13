import P11.SentinelSpacing

/-! Connect the distance arithmetic to the actual selected parse
occurrences. The gcd witness is obtained from accepting derivations
for all physical distances, and the shortest gap realizes the
double-sentinel collapse. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N} [Semigroup S]

namespace Plan

/-- In the actual reaching context, install the first of two
retained sentinels. Both exterior pieces of the original parse
remain pure; the suffix includes the intervening gap and the
unchanged second seed. -/
theorem first_seed_witness (m : Plan G X) (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    {a : A} (hp : m.original.Pure a) {gap : List (Slot G)} {last : Slot G}
    (hg : m.layout.middle = [(gap,last)]) {b : ℕ}
    (hb₁ : (m.layout.first.word false).length=b) (hb₂ : (last.word false).length=b)
    {ω : FreeMonoid A} (hω : ofList (m.layout.first.word true)=ω) :
    ∃ L R : ℕ, L+b+R=m.original.yield.length ∧
      (Layout.oldGap gap).length+b ≤ R ∧
      ofList c.prefixWord * ((FreeMonoid.of a)^L*ω*(FreeMonoid.of a)^R) *
        ofList c.suffixWord ∈ G.lang := by
  let w := m.layout
  let L := (Layout.oldGap w.front).length
  let g := (Layout.oldGap gap).length
  let E := (Layout.oldGap w.back).length
  have hw : ∀ t ∈ w.seedWord (fun _ => false) 0, t=a := by
    rw [← m.replaySeeds_yield, m.replaySeeds_all_old]
    exact hp
  have hlast : AllA a (last.word false) := by
    intro t ht
    apply hw t
    simp only [w,Layout.seedWord,hg,Layout.seedBody,List.append_nil]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ ht))
  obtain ⟨hf,he,hm⟩ := w.seedGap_pure hw
  let A := FreeMonoid.of a
  have hfront : ofList (Layout.oldGap w.front) = A^L := allA_power hf
  have hgap : ofList (Layout.oldGap gap) = A^g := allA_power (hm (gap,last) (by simp [w,hg]))
  have hback : ofList (Layout.oldGap w.back) = A^E := allA_power he
  have hlast' : ofList (last.word false)=A^b := (allA_power hlast).trans (by rw [hb₂])
  have hlen := congrArg List.length (m.replaySeeds_yield (fun _ => false) 0)
  rw [m.replaySeeds_all_old] at hlen
  simp only [Layout.seedWord,hg,Layout.seedBody,List.append_nil,List.length_append,hb₁,hb₂] at hlen
  refine ⟨L,g+b+E,?_,by omega,?_⟩
  · dsimp only [L,g,E,w]
    omega
  · have ha := c.plug_mem_lang hy (m.replaySeeds (fun i => i==0) 0)
    rw [m.replaySeeds_yield] at ha
    simpa only [w,Layout.seedWord,hg,Layout.seedBody,Nat.reduceAdd,beq_self_eq_true,
      (show ((1:ℕ)==0) = false by rfl),List.append_nil,ofList_append,hω,hlast',
      hfront,hgap,hback,pow_add,mul_assoc] using ha

end Plan

namespace SharedSentinels

def starts {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U : ℕ}
    (v : SharedSentinels p s K e P U) : List ℕ := (v.mark.locations 0).map Prod.fst

theorem starts_lt {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U : ℕ}
    (v : SharedSentinels p s K e P U) : ∀ i ∈ v.starts, i<p.yield.length := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have h := (v.mark.location_bounds 0 hx).2
  have hp := Located.width_pos x
  omega

theorem starts_length {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U : ℕ}
    (v : SharedSentinels p s K e P U) : v.starts.length = v.mark.selected.length :=
  (List.length_map ..).trans (v.mark.locations_length 0)

/-- Recover a pair of real marked occurrences from the physical
distance enumeration. The distance equals original seed width
plus the untouched literal gap, even when other seeds were skipped. -/
theorem witness_physical_distance {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U T : ℕ}
    (v : SharedSentinels p s K e P U) {a : A} (hp : p.Pure a)
    (ha : s (FreeMonoid.of a) = (e : WithOne S)) (hsub : WordSubst G.lang s)
    (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    {D : ℕ} (hD : D ∈ distances v.starts) :
    v.pureLength ≤ D ∧ WitnessedCommute G.lang (FreeMonoid.of a) (ofList v.literal) D ∧
      WordDist G.lang (ofList v.literal * (FreeMonoid.of a)^(D-v.pureLength) * ofList v.literal)
        (ofList v.literal * (FreeMonoid.of a)^D) ∧
      ∃ L R : ℕ, L+v.pureLength+R=p.yield.length ∧ D≤R ∧
        ofList c.prefixWord * ((FreeMonoid.of a)^L*ofList v.literal*(FreeMonoid.of a)^R) *
          ofList c.suffixWord ∈ G.lang := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hD
  change (x,y) ∈ orderedPairs ((v.mark.locations 0).map Prod.fst) at hxy
  rw [orderedPairs_map] at hxy
  obtain ⟨⟨i,j⟩,hij,he⟩ := List.mem_map.mp hxy
  change (i.1,j.1) = (x,y) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨pre,mid,post,h⟩ := mem_orderedPairs.mp hij
  obtain ⟨m,hpos⟩ := v.mark.retain_located_pair 0 h
  have hsel : m.selected = [i.2,j.2] := by rw [← m.locations_selected 0,hpos]; rfl
  have hi : i.2 ∈ v.mark.selected := by
    rw [← v.mark.locations_selected 0]
    exact List.mem_map.mpr ⟨i,by simp [h],rfl⟩
  have hj : j.2 ∈ v.mark.selected := by
    rw [← v.mark.locations_selected 0]
    exact List.mem_map.mpr ⟨j,by simp [h],rfl⟩
  obtain ⟨gap,g,hgap,hg,hw,hc⟩ := v.retained_pair_witnesses hp ha hsub short c hy hi hj m hsel
  have ha₁ : (m.compile short).layout.first = i.2 := (List.cons.inj ((m.compile_selected short).trans hsel)).1
  have hf := (v.same_choices i.2 hi).2.1
  have hl := m.compile_locations short 0
  rw [hpos,Layout.locations,hgap,Layout.bodyPositions] at hl
  have hcoords := congrArg (fun xs : List (Located G) => xs.map Prod.fst) hl
  simp only [Layout.bodyPositions,List.map_cons,List.map_nil,Nat.zero_add, List.cons.injEq,and_true] at hcoords
  have hsum : i.1+g+v.pureLength = j.1 := by
    have h₂ := hcoords.2
    rw [ha₁] at h₂
    change (Layout.oldGap (m.compile short).layout.front).length +
      i.2.2.before.yield.length + (Layout.oldGap gap).length = j.1 at h₂
    rw [hf] at h₂
    omega
  have hd : j.1-i.1 = g+v.pureLength := by omega
  change v.pureLength ≤ j.1-i.1 ∧
    WitnessedCommute G.lang (FreeMonoid.of a) (ofList v.literal) (j.1-i.1) ∧
    WordDist G.lang (ofList v.literal * (FreeMonoid.of a)^((j.1-i.1)-v.pureLength) * ofList v.literal)
      (ofList v.literal * (FreeMonoid.of a)^(j.1-i.1)) ∧
    ∃ L R : ℕ, L+v.pureLength+R=p.yield.length ∧ j.1-i.1≤R ∧
      ofList c.prefixWord * ((FreeMonoid.of a)^L*ofList v.literal*(FreeMonoid.of a)^R) *
        ofList c.suffixWord ∈ G.lang
  rw [hd]
  let plan := m.compile short
  have hpo : plan.original.Pure a := by rw [m.compile_original]; exact hp
  have hb₁ : (plan.layout.first.word false).length=v.pureLength := by
    rw [ha₁]; exact hf
  have hb₂ : (j.2.word false).length=v.pureLength := (v.same_choices j.2 hj).2.1
  have hω : ofList (plan.layout.first.word true) = ofList v.literal := by
    rw [ha₁]; exact congrArg ofList (v.same_choices i.2 hi).2.2
  obtain ⟨L,R,hlen,hR,hword⟩ := plan.first_seed_witness c hy hpo hgap hb₁ hb₂ hω
  rw [m.compile_original] at hlen
  rw [← hg] at hR
  exact ⟨by omega,hw,by simpa only [Nat.add_sub_cancel] using hc,L,R,hlen,hR,hword⟩

/-- All ingredients of the shortest-gap Euclidean step, with bounds
expressed in the same P as the dense sentinel statement. -/
theorem spacing_witnesses {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U T : ℕ}
    (v : SharedSentinels p s K e P U) {a : A} (hp : p.Pure a)
    (ha : s (FreeMonoid.of a) = (e : WithOne S)) (hsub : WordSubst G.lang s)
    (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial) :
    ∃ d₀, d₀ ∈ distances v.starts ∧ 0<d₀ ∧ d₀<2*P ∧ v.pureLength≤d₀ ∧
      (∀ D ∈ distances v.starts, d₀≤D ∧ distanceGcd (distances v.starts) ∣ D) ∧
      0 < distanceGcd (distances v.starts) ∧
      WitnessedCommute G.lang (FreeMonoid.of a) (ofList v.literal) (distanceGcd (distances v.starts)) ∧
      WordDist G.lang
        (ofList v.literal * (FreeMonoid.of a)^(d₀-v.pureLength) * ofList v.literal)
        (ofList v.literal * (FreeMonoid.of a)^d₀) ∧
      ∃ L R : ℕ, L+v.pureLength+R=p.yield.length ∧ d₀≤R ∧
        ofList c.prefixWord * ((FreeMonoid.of a)^L*ofList v.literal*(FreeMonoid.of a)^R) *
          ofList c.suffixWord ∈ G.lang := by
  have hcount : 3 ≤ v.starts.length := by rw [v.starts_length]; exact v.at_least_three
  have hprec : v.starts.Pairwise (· < ·) := v.mark.locations_strict 0
  obtain ⟨d₀,hmem,hpos,hmin⟩ := exists_minimum_distance hprec (by omega)
  have hn : 0 < p.yield.length := List.length_pos_of_ne_nil p.yield_ne_nil
  have hspan := diameter_lower hn hprec v.starts_lt hmin
  have hdense : p.yield.length ≤ v.starts.length*P := by rw [v.starts_length]; exact v.dense
  have hd₀ := minimum_dense_bound (by omega) hspan hdense
  have han := v.witness_physical_distance hp ha hsub short c hy hmem
  have hleft : s (FreeMonoid.of a)*s (ofList v.literal)=s (ofList v.literal) := by
    rw [ha,v.evaluated,← WithOne.coe_mul,v.absorbs_left]
  have hright : s (ofList v.literal)*s (FreeMonoid.of a)=s (ofList v.literal) := by
    rw [ha,v.evaluated,← WithOne.coe_mul,v.absorbs_right]
  have hw (D : ℕ) (hD : D ∈ distances v.starts) :
      WitnessedCommute G.lang (FreeMonoid.of a) (ofList v.literal) D :=
    (v.witness_physical_distance hp ha hsub short c hy hD).2.1
  exact ⟨d₀,hmem,hpos,hd₀,han.1,fun D hD => ⟨hmin D hD,distanceGcd_dvd hD⟩,
    distanceGcd_pos hmem hpos, witness_distanceGcd hsub hright hleft _ hw ⟨d₀,hmem⟩,han.2.2⟩

end SharedSentinels
end P11.FixedTyping.BinaryCFG
