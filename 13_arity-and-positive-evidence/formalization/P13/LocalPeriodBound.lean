import P13.WindowRanks
import P13.WindowDrop

namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S]
variable {G : BinaryCFG N A} {X : N}

variable [Fintype N] [DecidableEq N] {Z : N}

/-- Paper 13 Lemma 5.6 with the chosen explicit constant instead
of big-O notation. R can be any positive-period cutoff in the
original power, and the parse may be a non-initial subtree. -/
theorem local_period_bound (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T) :
    let P := (2*p.height+1+Fintype.card N)*T
    let ℓ := (possibleImageRanks (s a)).card
    let M := descentMultiplier a.val.length (siteQuota S) (levelGamma a.val.length (siteQuota S) ℓ)
    R<2*(M*(Fintype.card N)^2*P^2)^ℓ := by
  classical
  let b := a.val.length
  let n := Fintype.card N
  let P := (2*p.height+1+n)*T
  let ℓ := (possibleImageRanks (s a)).card
  let r := siteQuota S
  let γ := levelGamma b r
  let M := descentMultiplier b r (γ ℓ)
  let c := M*n^2*P^2
  have hr : 0<r := by dsimp [r,siteQuota]; omega
  letI : Nonempty N := ⟨X⟩
  have hn : 0<n := Fintype.card_pos
  have hP : 0<P := Nat.mul_pos (by omega) hT
  have hM : 0<M := descentMultiplier_positive _ _ _
  have hc : 0<c := Nat.mul_pos (Nat.mul_pos hM (pow_pos hn _)) (pow_pos hP _)
  have hγ := levelGamma_mono (b:=b) hr
  let ranks := possibleImageRanks (s a)
  let d := ranks.orderEmbOfFin (show ranks.card=ℓ from rfl)
  have index (y : ℕ) (hy : y∈ranks) : ∃ j, d j=y := by
    change y∈Set.range d
    rw [show Set.range d=(ranks : Set ℕ) from ranks.range_orderEmbOfFin rfl]
    exact hy
  -- After t rounds only the bottom ℓ-t entries of the fixed list remain.
  have reach (t : ℕ) (ht : t≤ℓ) (k : ℕ) (hk : k+scale c t≤R) :
      ∃ v : CopyChange p pre.length b k (scale c t) (γ t*P),
        ∃ j : Fin ℓ, v.val.imageRank s=d j ∧ j.val+t<ℓ := by
    induction t generalizing k with
    | zero =>
      have hp : b≤b*P := by simpa using Nat.mul_le_mul_left b hP
      obtain ⟨w,hw⟩ := aligned_one_copy a s pre post hWord hk
        (by rw [scale_zero]; decide) hp
      obtain ⟨j,hj⟩ := index _ (imageRank_mem (s a) (s a) le_rfl)
      exact ⟨w,j,hw.trans hj.symm,j.isLt⟩
    | succ t ih =>
      let u : Fin ℓ := ⟨ℓ-1-t,by omega⟩
      have small (i : ℕ) (hi : i+scale c t≤R) :
          ∃ v : CopyChange p pre.length b i (scale c t) (γ t*P), v.val.imageRank s≤d u := by
        obtain ⟨v,j,hj,h⟩ := ih (by omega) i hi
        exact ⟨v,hj.trans_le (d.monotone (show j.val≤ℓ-1-t by omega))⟩
      have h2 : 2≤scale c t := by simpa only [scale_zero] using scale_mono hc (Nat.zero_le t)
      rw [scale_succ] at hk ⊢
      have drop := window_drop p C hZ a s hSub idem hR pre post hWord short hT
        k (scale c t) (γ t) (γ ℓ) (d u) h2 (hγ ht) small hk
      obtain ⟨v,hv⟩ := not_forall.mp drop
      have lt := Nat.lt_of_not_ge hv
      have top := (Finset.mem_filter.mp (ranks.orderEmbOfFin_mem rfl u)).2
      obtain ⟨j,hj⟩ := index _ (imageRank_mem (s a) (s v.val.word) (lt.le.trans top))
      have hju : j.val<ℓ-1-t := d.lt_iff_lt.mp (hj.trans_lt lt)
      exact ⟨v,j,hj.symm,by omega⟩
  apply Nat.lt_of_not_ge
  intro fit
  obtain ⟨_,j,_,hj⟩ := reach ℓ le_rfl 0 (by rw [Nat.zero_add]; exact fit)
  omega


/-- At the manuscript's cutoff R=min(ν,ρ), the remaining copies
stay unchanged in the exterior of the original subtree. -/
theorem local_period_cutoff (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {ν R : ℕ} (hCut : (R : WithTop ℕ)=min (ν : WithTop ℕ) (period G.lang a))
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T) :
    let P := (2*p.height+1+Fintype.card N)*T
    let ℓ := (possibleImageRanks (s a)).card
    let M := descentMultiplier a.val.length (siteQuota S) (levelGamma a.val.length (siteQuota S) ℓ)
    R<2*(M*(Fintype.card N)^2*P^2)^ℓ := by
  have hν' : (R : WithTop ℕ)≤(ν : WithTop ℕ) :=
    calc
      _ = min (ν : WithTop ℕ) (period G.lang a) := hCut
      _ ≤ _ := min_le_left _ _
  have hν : R≤ν := WithTop.coe_le_coe.mp hν'
  have hρ : (R : WithTop ℕ)≤period G.lang a := by rw [hCut]; exact min_le_right _ _
  let tail := powerWord a.val.toList (ν-R)++post
  have h : p.yield=pre++powerWord a.val.toList R++tail := by
    have he : powerWord a.val.toList R++powerWord a.val.toList (ν-R) =
        powerWord a.val.toList ν := by rw [←powerWord_add,Nat.add_sub_of_le hν]
    rw [hWord]
    simp only [tail,←List.append_assoc]
    simpa only [List.append_assoc] using congrArg (fun w => (pre++w)++post) he.symm
  exact local_period_bound p C hZ a s hSub idem hρ pre tail h short hT

end P13.OneHole
