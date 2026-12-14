import P13.LocalPeriodBound

/-! Stage 5, Lemma 5.6: choose a single inner window inside an
actual site of the current outer window. The minimum from that
one inner window suffices for the strict rank descent. -/
namespace P13.OneHole.Stage5
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod
open P13.OneHole

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N] [DecidableEq N]
variable {G : BinaryCFG N A} {X Z : N}

omit [Fintype N] [DecidableEq N] in
theorem guarded_contains_site (p : Parse G X) {Y : N} {a : List A} {R base : ℕ}
    (g : GuardedFrame p Y a R base) :
    g.lo≤g.frame.site.context.prefixWord.length ∧
      g.frame.site.context.prefixWord.length+g.frame.width≤g.hi := by
  have hl := g.frame.insideLeft
  unfold GuardedFrame.lo GuardedFrame.hi FramedSite.lo FramedSite.hi FramedSite.offset
  omega

private theorem last_third_ge_five {b r γ n P B : ℕ} (hn : 0<n) (hp : 0<P) (hb : 2≤B) :
    5≤(descentMultiplier b r γ*n^2*P^2*B)/3 := by
  let c := 2*(2*b^2*exchangeBudget r γ+3)+2
  have h : descentMultiplier b r γ*n^2*P^2*B=(c*n^2*P^2*B)*3 := by
    unfold descentMultiplier c
    ac_rfl
  rw [h,Nat.mul_div_cancel _ (by decide : 0<3)]
  have hc : 5≤c := by dsimp only [c]; omega
  simpa only [Nat.mul_one] using
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc (show 1≤n^2 from pow_pos hn _))
      (show 1≤P^2 from pow_pos hp _)) (show 1≤B by omega)

set_option maxHeartbeats 2500000 in
/-- A lower bound on all bounded changes in the outer window must
be strictly smaller than the attained minimum in the chosen
inner window. No hypothesis about other inner windows occurs. -/
theorem single_nested_step (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T)
    (K B γ γmax : ℕ) (hB : 2≤B) (hMax : nextGamma a.val.length (siteQuota S) γ≤γmax) :
    let b := a.val.length
    let P := (2*p.height+1+Fintype.card N)*T
    let D := descentMultiplier b (siteQuota S) γmax*(Fintype.card N)^2*P^2*B
    K+D≤R →
      ∃ k, K≤k ∧ k+B≤K+D ∧
        ∀ v : CopyChange p pre.length b k B (γ*P),
          ∃ w : CopyChange p pre.length b K D (nextGamma b (siteQuota S) γ*P),
            w.val.imageRank s<v.val.imageRank s := by
  classical
  let b := a.val.length
  let n := Fintype.card N
  let H := (2*p.height+1)*T
  let P := (2*p.height+1+n)*T
  let E := 2*H+n*T
  let r := siteQuota S
  let γ' := nextGamma b r γ
  let D := descentMultiplier b r γmax*n^2*P^2*B
  let U := D/3
  change K+D≤R → _
  intro hFit
  letI : Nonempty N := ⟨X⟩
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  have hn : 0<n := Fintype.card_pos
  have hP : 0<P := Nat.mul_pos (by omega) hT
  have hHP : H+n*T=P := by simp only [H,P,Nat.add_mul]
  have hH : H≤P := by omega
  have hE : E≤2*P := by dsimp only [E]; omega
  have hSmallH : 2*p.height+1≤H := by
    dsimp only [H]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*p.height+1) hT
  have hU : 5≤U := last_third_ge_five (b:=b) (r:=r) (γ:=γmax) hn hP hB
  have hThird : 3*U≤D := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self D 3
  have hFit' : K+3*U≤R := (Nat.add_le_add_left hThird K).trans hFit
  have hTail : K+2*U+U≤R := by omega
  obtain ⟨Y,gs,hWin,_,hOrd,hCount,hReplace⟩ :=
    select_guarded_frames p C hZ a s hSub idem hR pre post hWord short (K+2*U) U B hTail hU hB
  have hCount' : U-4<(2*n*b^2*gs.length+2*H+1)*(B+2) := by
    exact hCount.trans_le (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_left (show 2*p.height≤2*H by omega) _) _))
  have contradiction_from_count
      (he : gs.length≤r+9*r.choose 3*n*(5*(γ'*P)+E+1)^2) : False := by
    have hLen : 5*(γ'*P)+E+1≤5*(γmax*P)+E+1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right P hMax)) E) 1
    exact level_budget_contradiction (b:=b) (r:=r) (γ:=γmax) (B:=B)
      hn hP hB hH hE hCount'
      (he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLen 2)) _))
  have hNotEmpty : gs≠[] := by
    intro he
    apply contradiction_from_count
    simp [he]
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil gs hNotEmpty
  obtain ⟨k,hK,hInsideL,hInsideR⟩ := g.inner_grid hb (hWin g hg).2.2.2.2
  have hG := guarded_contains_site p g
  have hl : K≤k := by
    have hA : pre.length+(K+2*U)*b≤pre.length+k*b :=
      (hWin g hg).1.trans (hG.1.trans hInsideL.le)
    have hMul : (K+2*U)*b≤k*b := Nat.le_of_add_le_add_left hA
    exact (Nat.le_add_right K _).trans (Nat.le_of_mul_le_mul_right hMul hb)
  have hr' : k+B≤K+D := by
    have hA : pre.length+(k+B)*b≤pre.length+(K+3*U)*b := by
      have hh := hInsideR.trans (hG.2.trans (hWin g hg).2.1)
      simpa only [show K+2*U+U=K+3*U by omega] using hh
    have hMul : (k+B)*b≤(K+3*U)*b := Nat.le_of_add_le_add_left hA
    exact (Nat.le_of_mul_le_mul_right hMul hb).trans (Nat.add_le_add_left hThird K)
  refine ⟨k,hl,hr',?_⟩
  intro v
  by_contra! hOuter
  obtain ⟨alt,z,hz,hzLen,hzLeft,_,hzRank⟩ := g.short_word s a idem short v.val hInsideL hInsideR
  have hCommon (g' : GuardedFrame p Y a.val.toList R pre.length) (hg' : g'∈gs) :
      paddedReplacement g'.frame alt=z.val.toList :=
    ((hReplace alt).2.1 g' hg' g hg).trans hz.symm
  have hBudget : r*(z.val.length+H)≤γ'*P := short_word_display_budget hP hH hzLen
  have hWin' : ∀ g∈gs, pre.length+(K+2*U)*b≤g.lo ∧ g.hi≤pre.length+(K+3*U)*b ∧
      (g.lo-pre.length)%b=0 ∧ (g.hi-pre.length)%b=0 := by
    intro g hg
    obtain ⟨hl,hr,hm,hmod,_⟩ := hWin g hg
    exact ⟨hl,by simpa only [show K+2*U+U=K+3*U by omega] using hr,hm,hmod⟩
  have hFloor : ∀ w : CopyChange p pre.length b K (3*U) (γ'*P),
      v.val.imageRank s≤w.val.imageRank s := CopyChange.floor_of_super s hThird hOuter
  exact contradiction_from_count (guarded_group_bound s hSub a z idem hzLeft C hZ hR pre post hWord
    K U hFit' gs alt short hWin' hOrd hCommon hBudget
    (fun w hl hr => hFloor ⟨w,hl,hr⟩) hzRank)


set_option maxHeartbeats 1800000 in
/-- The same explicit quantitative bound as the legacy checker,
now obtained by a single nested chain of attained minima.
At each induction step the recursive call is made only at the
one child window returned by physical site selection. -/
theorem local_period_nested (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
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
  have chain (t : ℕ) (ht : t≤ℓ) (k : ℕ) (hk : k+scale c t≤R) :
      ∃ v : CopyChange p pre.length b k (scale c t) (γ t*P),
        (∀ u : CopyChange p pre.length b k (scale c t) (γ t*P),
          v.val.imageRank s≤u.val.imageRank s) ∧
        ∃ j : Fin ℓ, v.val.imageRank s=d j ∧ j.val+t<ℓ := by
    induction t generalizing k with
    | zero =>
      have hp : b≤b*P := by simpa using Nat.mul_le_mul_left b hP
      obtain ⟨w,hw⟩ := aligned_one_copy a s pre post hWord hk
        (by rw [scale_zero]; decide) hp
      obtain ⟨v,hv⟩ := CopyChange.min_rank s ⟨w⟩
      have hTop : v.val.imageRank s≤(ImageReturn.image (s a : WithOne S)).ncard := (hv w).trans_eq hw
      obtain ⟨j,hj⟩ := index _ (imageRank_mem (s a) (s v.val.word) hTop)
      exact ⟨v,hv,j,hj.symm,j.isLt⟩
    | succ t ih =>
      have h2 : 2≤scale c t := by simpa only [scale_zero] using scale_mono hc (Nat.zero_le t)
      rw [scale_succ] at hk ⊢
      obtain ⟨j,_,hWithin,hDrop⟩ :=
        single_nested_step p C hZ a s hSub idem hR pre post hWord short hT k (scale c t) (γ t)
          (γ ℓ) h2 (hγ ht) hk
      obtain ⟨inner,_,i,hI,hRank⟩ := ih (by omega) j (hWithin.trans hk)
      obtain ⟨w,hw⟩ := hDrop inner
      obtain ⟨outer,hMin⟩ := CopyChange.min_rank s ⟨w⟩
      have hLess : outer.val.imageRank s<d i := (hMin w).trans_lt (hw.trans_eq hI)
      have hTop := (Finset.mem_filter.mp (ranks.orderEmbOfFin_mem rfl i)).2
      obtain ⟨i',hi'⟩ := index _ (imageRank_mem (s a) (s outer.val.word) (hLess.le.trans hTop))
      have hII : i'.val < i.val := d.lt_iff_lt.mp (hi'.trans_lt hLess)
      exact ⟨outer,hMin,i',hi'.symm,by omega⟩
  apply Nat.lt_of_not_ge
  intro fit
  obtain ⟨_,_,j,_,hj⟩ := chain ℓ le_rfl 0 (by rw [Nat.zero_add]; exact fit)
  omega

/-- Stage-5 version at the printed cutoff `min ν (period L A)`. -/
theorem local_period_nested_cutoff (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {ν R : ℕ} (hCut : (R : WithTop ℕ)=min (ν : WithTop ℕ) (period G.lang a))
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T) :
    let P := (2*p.height+1+Fintype.card N)*T
    let ℓ := (possibleImageRanks (s a)).card
    let M := descentMultiplier a.val.length (siteQuota S) (levelGamma a.val.length (siteQuota S) ℓ)
    R<2*(M*(Fintype.card N)^2*P^2)^ℓ := by
  have hν' : (R : WithTop ℕ)≤(ν : WithTop ℕ) := by rw [hCut]; exact min_le_left _ _
  have hν : R≤ν := WithTop.coe_le_coe.mp hν'
  have hρ : (R : WithTop ℕ)≤period G.lang a := by rw [hCut]; exact min_le_right _ _
  let tail := powerWord a.val.toList (ν-R)++post
  have h : p.yield=pre++powerWord a.val.toList R++tail := by
    have he : powerWord a.val.toList R++powerWord a.val.toList (ν-R) =
        powerWord a.val.toList ν := by rw [←powerWord_add,Nat.add_sub_of_le hν]
    rw [hWord]
    simp only [tail,←List.append_assoc]
    simpa only [List.append_assoc] using congrArg (fun w => (pre++w)++post) he.symm
  exact local_period_nested p C hZ a s hSub idem hρ pre tail h short hT

end P13.OneHole.Stage5
