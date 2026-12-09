import P11.SentinelScaleElimination

/-! Obtain a genuinely short pure distribution representative
from a family of shared sentinels. The observer-group size remains
explicit in the bound. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N}

namespace CanonicalWindow

variable {L : Set (FreeMonoid A)} {a ω : FreeMonoid A} {n b P d exterior : ℕ}

abbrev residue (w : CanonicalWindow L a ω n b P d exterior) (D : ℕ) : Prop :=
  ∀ u, w.leastDistance≤u → d ∣ u →
    (w.leftWord*(a^(u-w.leastDistance)*(ω*a^(w.leastDistance-b)))*w.rightWord ∈ L ↔
      D ∣ max w.value u - min w.value u)

abbrev singleton (w : CanonicalWindow L a ω n b P d exterior) : Prop :=
  ∀ u, w.leastDistance≤u → d ∣ u →
    (w.leftWord*(a^(u-w.leastDistance)*(ω*a^(w.leastDistance-b)))*w.rightWord ∈ L ↔ u=w.value)

theorem residue_unique (w : CanonicalWindow L a ω n b P d exterior) {D E : ℕ}
    (hD : d ∣ D) (hE : d ∣ E) (h₁ : w.residue D) (h₂ : w.residue E) : D=E := by
  have aux {s t : ℕ} (hs : d ∣ s) (h₁ : w.residue s) (h₂ : w.residue t) : t ∣ s := by
    have hh : w.leastDistance≤w.value+s := w.least_le_value.trans (Nat.le_add_right ..)
    have hd := Nat.dvd_add w.value_multiple hs
    have he : max w.value (w.value+s)-min w.value (w.value+s)=s := by omega
    have ha := (h₁ _ hh hd).mpr (he.symm ▸ dvd_rfl)
    simpa only [he] using (h₂ _ hh hd).mp ha
  exact Nat.dvd_antisymm (aux hE h₂ h₁) (aux hD h₁ h₂)

theorem singleton_not_residue (w : CanonicalWindow L a ω n b P d exterior) {D : ℕ}
    (hd : d ∣ D) (hD : 0<D) (hs : w.singleton) (hr : w.residue D) : False := by
  have hle : w.leastDistance≤w.value+D := w.least_le_value.trans (Nat.le_add_right ..)
  have hm := Nat.dvd_add w.value_multiple hd
  have he : max w.value (w.value+D)-min w.value (w.value+D)=D := by omega
  have hh := (hs _ hle hm).mp ((hr _ hle hm).mpr (he.symm ▸ dvd_rfl))
  omega

end CanonicalWindow

namespace SharedSentinels

variable [Fintype N] [DecidableEq N] [Semigroup S] [Finite S]
variable {p : Parse G X} {s : PosWord A →ₙ* S}
variable {K : MinimalIdeal S} {e : S} {P U : ℕ}

/-- A uniform polynomial for fixed base B. It only uses the
grammar height bound, the chosen reaching context, and the polynomial
seed length and density parameters. -/
def representativeCost (B P U T N E : ℕ) : ℕ :=
  let L := (B+2)*(2*U)+(B+1)*(2*N*T)+2*P
  let F := N*(B^2*(B*P)^B+2*P)*L+(B*(B*P)^B+2*P)
  let R := 4+N*(E+4*P+N*L+F+1)^2*(N*L+1)^2*(N+1)
  8*B^8*(2*P)*(B*P)^B*R^(8*B)+4*P

theorem representative_from_shared_sentinels
    (v : SharedSentinels p (extendTyping s) K e P U)
    {a : A} (hp : p.PureBest a) (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S))
    (he : e*e=e) (hsub : PositiveWordSubst G.lang s) {T : ℕ} (short : ShortChoice G T)
    (c : ParseContext G X Y) (hy : Y ∈ G.initial) :
    ∃ j, 0<j ∧ j ≤ representativeCost (4*(v.anchorGroupSize+2)) P U T
      (Fintype.card N) (c.prefixWord.length+c.suffixWord.length) ∧
      WordDist G.lang ((FreeMonoid.of a)^p.yield.length) ((FreeMonoid.of a)^j) := by
  let N₀ := Fintype.card N
  let E := c.prefixWord.length+c.suffixWord.length
  let B := 4*(v.anchorGroupSize+2)
  let d := distanceGcd (distances v.starts)
  let a₀ := FreeMonoid.of a
  let L := (B+2)*(2*U)+(B+1)*(2*N₀*T)+2*P
  let F := N₀*(B^2*(B*P)^B+2*P)*L+(B*(B*P)^B+2*P)
  let R := 4+N₀*(E+4*P+N₀*L+F+1)^2*(N₀*L+1)^2*(N₀+1)
  let W := 8*B^8*(2*P)*(B*P)^B*R^(8*B)
  change ∃ j, 0<j ∧ j≤W+4*P ∧ WordDist G.lang (a₀^p.yield.length) (a₀^j)
  have hp' : p.Pure a := hp.1
  obtain ⟨w,hm,hmin⟩ := v.canonical_window_pinned hp' ha he (wordSubst_extendTyping hsub) short c hy
  obtain ⟨J,hJ,hgrid,_,hbad⟩ := v.exists_cover_and_bad_bound hp v.anchorGroupSize
  change J≤N₀ at hJ
  have hB : 8≤B := by dsimp [B]; omega
  have hR : 4≤R := Nat.le_add_right _ _
  have hd : d≤w.leastDistance := Nat.le_of_dvd w.distance_pos w.divides_distance
  have hdist := w.distance_bound
  have hE : w.leftWord.length+w.rightWord.length≤E+4*P := by
    have h := w.exterior_bound
    change w.leftWord.length+w.rightWord.length<E+2*d at h
    omega
  have hL : v.uniformCodeLength T w.leastDistance≤L := by
    have hh : v.anchorGroupSize ≤ B := by dsimp [B]; omega
    have hheight : p.height≤N₀ := hp.height_le_card
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (show w.leastDistance-v.pureLength≤2*P by omega)
    · exact Nat.mul_le_mul (Nat.add_le_add_right hh _) v.length_bound
    · exact Nat.mul_le_mul (Nat.add_le_add_right hh _)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hheight))
  have quantitative (Λ : ℕ) (hΛ : 0<Λ) (hcap : Λ≤w.value)
      (hperiod : ∀ q>0, WordDist G.lang a₀ (a₀^(1+q)) →
        w.residue (Nat.lcm d q) → Λ≤Nat.lcm d q) : Λ≤W := by
    have hl : Λ≤B^J := hcap.trans (w.value_le.trans hgrid)
    refine (Grid.eliminate_eligible_scales v.starts.toFinset hB w.distance_pos hl hbad hR
      (fun levels bit hdesc hn hel => ?_)).trans ?_
    · have hh := v.retained_interchange_bound hp' ha hsub short c hy w hm hmin hB hgrid
        hΛ hcap hperiod levels hdesc hn hel
      let M := levels.length
      let bound := v.uniformCodeLength T w.leastDistance
      let bad := Grid.badCount B v.anchorGroupSize v.starts.toFinset J
      let filler := J*(B^(bad+2)+w.leastDistance)*bound+(B^(bad+1)+w.leastDistance)
      let lit := w.leftWord.length+w.rightWord.length+M*bound+filler
      change 2^(M/4)≤N₀*(lit+1)^2*(M*bound+1)^2*(M+1) at hh
      have hM : M≤J := by
        have nd : levels.Nodup := hdesc.imp (fun h => ne_of_gt h)
        change levels.length ≤ J
        rw [← List.toFinset_card_of_nodup nd,← Finset.card_range J]
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_range.mpr (hel _ (List.mem_toFinset.mp hi)).1
      have hM' : M≤N₀ := hM.trans hJ
      have hmL := Nat.mul_le_mul hM' hL
      have hf : filler≤F := by
        have ht := Grid.padding_polynomial_bound (L₀:=bound) (J:=J) (d₀:=w.leastDistance)
          (aLen:=1) (cost:=filler) hbad (by simpa only [Nat.one_mul] using Nat.le_refl filler)
        rw [Nat.one_mul] at ht
        exact ht.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hJ
          (Nat.add_le_add_left hdist.le _)) hL) (Nat.add_le_add_left hdist.le _))
      have hLit : lit≤E+4*P+N₀*L+F := Nat.add_le_add (Nat.add_le_add hE hmL) hf
      apply hh.trans
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left N₀
        (Nat.pow_le_pow_left (Nat.add_le_add_right hLit 1) 2))
        (Nat.pow_le_pow_left (Nat.add_le_add_right hmL 1) 2)) (Nat.add_le_add_right hM' 1)).trans
        (Nat.le_add_left _ 4)
    · dsimp only [W]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdist.le))
  have hn : 0<p.yield.length := List.length_pos_of_ne_nil p.yield_ne_nil
  have hwpos : 0<w.value := w.distance_pos.trans_le w.least_le_value
  have short_if_value (h : w.value≤W) :
      ∃ j, 0<j ∧ j≤W+4*P ∧ WordDist G.lang (a₀^p.yield.length) (a₀^j) := by
    have hnear := w.value_near
    change p.yield.length-2*d<w.value at hnear
    exact ⟨p.yield.length,hn,by omega,WordDist.refl _⟩
  rcases w.acceptance_test with hs | ⟨q,hq,hperiod,hres⟩
  · exact short_if_value (quantitative w.value hwpos (Nat.le_refl _) (by
      intro k hk _ hr
      exact (w.singleton_not_residue (Nat.dvd_lcm_left d k) (Nat.lcm_pos w.gcd_pos hk) hs hr).elim))
  · let D := Nat.lcm d q
    have hD : 0<D := Nat.lcm_pos w.gcd_pos hq
    have hmin' := quantitative (min w.value D) (lt_min hwpos hD) (min_le_left ..) (by
      intro k _ _ hr
      have eq := w.residue_unique (Nat.dvd_lcm_left d q) (Nat.dvd_lcm_left d k) hres hr
      exact (min_le_right w.value D).trans_eq eq)
    by_cases hle : w.value≤D
    · rw [min_eq_left hle] at hmin'
      exact short_if_value hmin'
    · rw [min_eq_right (by omega : D≤w.value)] at hmin'
      obtain ⟨j,hj,hjq,hwd⟩ := shorten_pure_power hq hn hperiod
      have hdq : q≤D := Nat.le_of_dvd hD (Nat.dvd_lcm_right d q)
      exact ⟨j,hj,hjq.trans (hdq.trans (hmin'.trans (Nat.le_add_right ..))),hwd⟩

end SharedSentinels
end P11.FixedTyping.BinaryCFG
