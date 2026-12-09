import P11.CFGSentinelPeriodData
import P11.SentinelCanonical

/-! A concrete fixed acceptance window in the original grammar,
obtained at a minimum-distance sentinel pair. The added exterior
has length below twice the spacing gcd. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N} [Semigroup S]

structure CanonicalWindow (L : Set (FreeMonoid A)) (a ω : FreeMonoid A)
    (n b P d exterior : ℕ) where
  leastDistance : ℕ
  leftWord : FreeMonoid A
  rightWord : FreeMonoid A
  value : ℕ
  distance_pos : 0<leastDistance
  distance_bound : leastDistance<2*P
  seed_le_distance : b≤leastDistance
  divides_distance : d ∣ leastDistance
  gcd_pos : 0<d
  value_near : n-2*d<value
  value_le : value≤n
  least_le_value : leastDistance≤value
  value_multiple : d ∣ value
  exterior_bound : leftWord.length+rightWord.length<exterior+2*d
  commutes : WordDist L ((ω*a^(leastDistance-b))*a^d) (a^d*(ω*a^(leastDistance-b)))
  collapses : WordDist L ((ω*a^(leastDistance-b))*(ω*a^(leastDistance-b)))
    (a^leastDistance*(ω*a^(leastDistance-b)))
  accepted : leftWord*(a^(value-leastDistance)*(ω*a^(leastDistance-b)))*rightWord ∈ L
  acceptance_test :
    (∀ u, leastDistance≤u → d ∣ u →
      (leftWord*(a^(u-leastDistance)*(ω*a^(leastDistance-b)))*rightWord ∈ L ↔ u=value)) ∨
    ∃ period>0, WordDist L a (a^(1+period)) ∧
      ∀ u, leastDistance≤u → d ∣ u →
        (leftWord*(a^(u-leastDistance)*(ω*a^(leastDistance-b)))*rightWord ∈ L ↔
          Nat.lcm d period ∣ max value u - min value u)

private theorem letter_pow_length (a : A) (n : ℕ) :
    ((FreeMonoid.of a)^n).length=n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, length_mul, ih, length_of]

namespace SharedSentinels

/-- The canonical word and its exact acceptance test, in a short
extension of any supplied reaching context. The comparison is in
the original CFG language. -/
theorem canonical_window_pinned {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U T : ℕ}
    (v : SharedSentinels p s K e P U) {a : A} (hp : p.Pure a)
    (ha : s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e) (hsub : WordSubst G.lang s)
    (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial) :
    ∃ w : CanonicalWindow G.lang (FreeMonoid.of a) (ofList v.literal) p.yield.length v.pureLength
      P (distanceGcd (distances v.starts)) (c.prefixWord.length+c.suffixWord.length),
      w.leastDistance ∈ distances v.starts ∧
        ∀ D ∈ distances v.starts, w.leastDistance≤D := by
  let A := FreeMonoid.of a
  let Ω := ofList v.literal
  let d := distanceGcd (distances v.starts)
  obtain ⟨d₀,hm,h₀,hP,hb,hall,hd,hcomm,hgap,L,R,hLR,hR,hacc⟩ :=
    v.spacing_witnesses hp ha hsub short c hy
  let g := d₀-v.pureLength
  let z := Ω*A^g
  have hdb : d₀=g+v.pureLength := (Nat.sub_add_cancel hb).symm
  have hdiv : d ∣ d₀ := (hall d₀ hm).2
  obtain ⟨hcommZ,hdup⟩ := canonical_identities hcomm.1 hgap hdiv
  let V := d*(L/d)+d*((R-g)/d)+d₀
  let left := ofList c.prefixWord*A^(L%d)
  let right := A^((R-g)%d)*ofList c.suffixWord
  have hRg : g≤R := by omega
  obtain ⟨hnear,hcap,hV,hdV,hword⟩ := canonical_shift hd h₀ hdb hdiv hRg hacc hcommZ
  have hcontext : left.length+right.length < c.prefixWord.length+c.suffixWord.length+2*d := by
    have hd' : 0 < d := hd
    have hL := Nat.mod_lt L hd'
    have hR' := Nat.mod_lt (R-g) hd'
    change (ofList c.prefixWord*A^(L%d)).length +
      (A^((R-g)%d)*ofList c.suffixWord).length < _
    simp only [A,length_mul,letter_pow_length]
    change c.prefixWord.length+L%d+((R-g)%d+c.suffixWord.length) < _
    omega
  have htype : s A * s z = s z := by
    have ha' : s A * s Ω = s Ω := by rw [ha,v.evaluated,← WithOne.coe_mul,v.absorbs_left]
    simp only [z,map_mul]
    rw [← mul_assoc,ha']
  have he' : s A*s A=s A := by rw [ha,← WithOne.coe_mul,he]
  have htest := canonical_acceptance_test hsub htype he' hV hdV hword
  rw [hLR] at hnear hcap
  exact ⟨⟨d₀,left,right,V,h₀,hP,hb,hdiv,hd,hnear,hcap,hV,hdV,hcontext,hcommZ,hdup,hword,htest⟩,
    hm,fun D hD => (hall D hD).1⟩

theorem canonical_window {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U T : ℕ}
    (v : SharedSentinels p s K e P U) {a : A} (hp : p.Pure a)
    (ha : s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e) (hsub : WordSubst G.lang s)
    (short : ShortChoice G T) (c : ParseContext G X Y) (hy : Y ∈ G.initial) :
    Nonempty (CanonicalWindow G.lang (FreeMonoid.of a) (ofList v.literal) p.yield.length v.pureLength
      P (distanceGcd (distances v.starts)) (c.prefixWord.length+c.suffixWord.length)) := by
  obtain ⟨w,_,_⟩ := v.canonical_window_pinned hp ha he hsub short c hy
  exact ⟨w⟩

end SharedSentinels
end P11.FixedTyping.BinaryCFG
