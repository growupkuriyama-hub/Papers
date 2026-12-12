import P11.CFGManySentinels
import P11.CFGLogScaleArithmetic

/-! Quantitative many-sentinel proof with a uniform logarithmic
scale exponent. The existence and distribution proof is unchanged. -/

namespace P11.FixedTyping.BinaryCFG

open FreeMonoid

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N}

namespace SharedSentinels

variable [Fintype N] [DecidableEq N] [Semigroup S] [Finite S]
variable {p : Parse G X} {s : PosWord A →ₙ* S}
variable {K : MinimalIdeal S} {e : S} {P U : ℕ}

/-- A uniform polynomial for fixed base B. It only uses the
grammar height bound, the chosen reaching context, and the polynomial
seed length and density parameters. -/
def representativeCostLog (B ell P U T N E : ℕ) : ℕ :=
  let L := (B+2)*(2*U)+(B+1)*(2*N*T)+2*P
  let F := N*(B^2*(B*P)^ell+2*P)*L+(B*(B*P)^ell+2*P)
  let R := 4+N*(E+4*P+N*L+F+1)^2*(N*L+1)^2*(N+1)
  8*B^8*(2*P)*(B*P)^ell*R^(8*ell)+4*P

theorem representative_from_shared_sentinels_log
    (v : SharedSentinels p (extendTyping s) K e P U)
    {ell : ℕ} (hbase : 4*(v.anchorGroupSize+2) ≤ 2^ell)
    {a : A} (hp : p.PureBest a) (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S))
    (he : e*e=e) (hsub : PositiveWordSubst G.lang s) {T : ℕ} (short : ShortChoice G T)
    (c : ParseContext G X Y) (hy : Y ∈ G.initial) :
    ∃ j, 0<j ∧ j ≤ representativeCostLog (4*(v.anchorGroupSize+2)) ell P U T
      (Fintype.card N) (c.prefixWord.length+c.suffixWord.length) ∧
      WordDist G.lang ((FreeMonoid.of a)^p.yield.length) ((FreeMonoid.of a)^j) := by
  let N₀ := Fintype.card N
  let E := c.prefixWord.length+c.suffixWord.length
  let B := 4*(v.anchorGroupSize+2)
  let d := distanceGcd (distances v.starts)
  let a₀ := FreeMonoid.of a
  let L := (B+2)*(2*U)+(B+1)*(2*N₀*T)+2*P
  let F := N₀*(B^2*(B*P)^ell+2*P)*L+(B*(B*P)^ell+2*P)
  let R := 4+N₀*(E+4*P+N₀*L+F+1)^2*(N₀*L+1)^2*(N₀+1)
  let W := 8*B^8*(2*P)*(B*P)^ell*R^(8*ell)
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
    refine (Grid.eliminate_eligible_scales_log v.starts.toFinset hB hbase w.distance_pos hl hbad hR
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
        have ht := Grid.padding_log_bound (L₀:=bound) (J:=J) (d₀:=w.leastDistance)
          (aLen:=1) (cost:=filler) hbase hbad (by simpa only [Nat.one_mul] using Nat.le_refl filler)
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
open scoped BigOperators

variable {N A S : Type*} {G : BinaryCFG N A} {X Y : N}
variable [Fintype N] [DecidableEq N] [Semigroup S] [Finite S]

def manySentinelCostLog (stateCount r q N T : ℕ) : ℕ :=
  let U := ((r-1)*N+1)*(N+2)*((2*q+1)*(N+2)*T)
  let P := N*(N+2)*U
  2*P + ∑ B ∈ Finset.range (4*(stateCount+2)+1),
    SharedSentinels.representativeCostLog B (Nat.clog 2 (4*(stateCount+2))) P U T N (N*T)

omit [Fintype N] [DecidableEq N] in
private theorem SharedSentinels.group_size_bound_log {p : Parse G X} {s : FreeMonoid A →* WithOne S}
    {K : MinimalIdeal S} {e : S} {P U : ℕ} (v : SharedSentinels p s K e P U) :
    Nat.card (Corner v.type) ≤ Nat.card S :=
  Nat.card_le_card_of_injective (fun x : Corner v.type => x.val) Subtype.val_injective

private theorem cost_mono_exterior_log (B ell P U T N x y : ℕ) (h : x≤y) :
    SharedSentinels.representativeCostLog B ell P U T N x ≤
      SharedSentinels.representativeCostLog B ell P U T N y := by
  unfold SharedSentinels.representativeCostLog
  dsimp only
  gcongr

omit [Fintype N] [DecidableEq N] [Finite S] in
private theorem positive_pure_type_log {s : PosWord A →ₙ* S} {a : A} {e : S}
    (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    {i : ℕ} (hi : 0 < i) : extendTyping s ((FreeMonoid.of a) ^ i) = (e : WithOne S) := by
  rw [map_pow,ha]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  clear hi
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,ih,← WithOne.coe_mul,he]

set_option maxHeartbeats 1200000 in
/-- For fixed finite typing and a fixed guard threshold, every
reachable label with a pure yield has a same-type positive pure
distribution representative with an explicit uniform polynomial bound.
The representative is not required to have a derivation at the label. -/
theorem many_sentinels_log
    {s : PosWord A →ₙ* S} (hsub : PositiveWordSubst G.lang s)
    (K : MinimalIdeal S) {a : A} {e : S}
    (ha : extendTyping s (FreeMonoid.of a) = (e : WithOne S)) (he : e*e=e)
    {q T : ℕ} (hT : 1≤T) (hshort : HasShort G T)
    (guard : GuardHypothesis (extendTyping s) K a q)
    {r : ℕ} (hr : 0 < r)
    (hi : ∀ x : S, (↑x : WithOne S)^r*(↑x : WithOne S)^r=(↑x : WithOne S)^r)
    (c : ParseContext G X Y) (hy : Y ∈ G.initial)
    (p : Parse G X) (hPure : p.Pure a) :
    ∃ j, 0<j ∧ j≤manySentinelCostLog (Nat.card S) r q (Fintype.card N) T ∧
      extendTyping s ((FreeMonoid.of a)^j) = (e : WithOne S) ∧
      ∀ t : Parse G X, t.Pure a → WordDist G.lang (ofList t.yield) ((FreeMonoid.of a)^j) := by
  let N₀ := Fintype.card N
  let U := ((r-1)*N₀+1)*(N₀+2)*((2*q+1)*(N₀+2)*T)
  let P := N₀*(N₀+2)*U
  let Bmax := 4*(Nat.card S+2)
  let ell := Nat.clog 2 Bmax
  let E := N₀*T
  let a₀ := FreeMonoid.of a
  let short : ShortChoice G T := fun p => chooseShort hshort p
  obtain ⟨c',hc⟩ := c.exists_short_reaching short
  obtain ⟨p',hp⟩ := p.exists_pureBest hPure
  have hn : 0<p'.yield.length := List.length_pos_of_ne_nil p'.yield_ne_nil
  let budget := manySentinelCostLog (Nat.card S) r q N₀ T
  have hrep : ∃ j, 0<j ∧ j≤budget ∧ WordDist G.lang (a₀^p'.yield.length) (a₀^j) := by
    by_cases hsmall : p'.yield.length≤2*P
    · exact ⟨p'.yield.length,hn,hsmall.trans (Nat.le_add_right ..),WordDist.refl _⟩
    · obtain ⟨v⟩ := p'.exists_dense_shared_sentinels (extendTyping s) K ha he hT short guard hr hi hp
        (Nat.lt_of_not_ge hsmall)
      let B := 4*(v.anchorGroupSize+2)
      have hB : B≤Bmax := by
        have hh : v.anchorGroupSize≤Nat.card S := by
          unfold SharedSentinels.anchorGroupSize
          rw [K.card_units_corner v.type_idempotent v.type_minimal]
          exact v.group_size_bound_log
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hh _)
      have hb : B ≤ 2^ell := hB.trans (Nat.le_pow_clog (by decide) Bmax)
      obtain ⟨j,hj,hbound,hwd⟩ := v.representative_from_shared_sentinels_log hb hp ha he hsub short c' hy
      refine ⟨j,hj,hbound.trans ((cost_mono_exterior_log B ell P U T N₀ _ _ hc).trans ?_),hwd⟩
      have hm : B ∈ Finset.range (Bmax+1) := Finset.mem_range.mpr (by omega)
      let f i := SharedSentinels.representativeCostLog i ell P U T N₀ E
      have hs : f B ≤ ∑ i ∈ Finset.range (Bmax+1), f i :=
        Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hm
      exact hs.trans (Nat.le_add_left _ _)
  obtain ⟨j,hj,hbudget,hwd⟩ := hrep
  refine ⟨j,hj,hbudget,positive_pure_type_log ha he hj,?_⟩
  intro t ht
  have ht' : 0<t.yield.length := List.length_pos_of_ne_nil t.yield_ne_nil
  have htp : ofList t.yield = a₀^t.yield.length := allA_power ht
  have hpp : ofList p'.yield = a₀^p'.yield.length := allA_power hp.pure
  have hsame : WordDist G.lang (ofList t.yield) (ofList p'.yield) := by
    apply wordSubst_extendTyping hsub
    · rw [htp,hpp,positive_pure_type_log ha he ht',positive_pure_type_log ha he hn]
    · exact ⟨ofList c'.prefixWord,ofList c'.suffixWord,c'.plug_mem_lang hy t,c'.plug_mem_lang hy p'⟩
  exact hsame.trans (hpp.symm ▸ hwd)

end P11.FixedTyping.BinaryCFG
