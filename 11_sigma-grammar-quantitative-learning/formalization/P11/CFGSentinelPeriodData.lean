import P11.SentinelSpacing

/-! Connect the distance arithmetic to the actual selected parse
occurrences. The gcd witness is obtained from accepting derivations
for all physical distances, and the shortest gap realizes the
double-sentinel collapse. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N} [Semigroup S]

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
        (ofList v.literal * (FreeMonoid.of a)^D) := by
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
      (ofList v.literal * (FreeMonoid.of a)^(j.1-i.1))
  rw [hd]
  exact ⟨by omega,hw,by simpa only [Nat.add_sub_cancel] using hc⟩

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
        (ofList v.literal * (FreeMonoid.of a)^d₀) := by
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
