import P13.LocalPeriodBound

/-! Local image-size descent with the actual pair budget of the revised
proof. The larger counting budget is not used as a premise on images. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N] [DecidableEq N]
variable {G : BinaryCFG N A} {X Z : N}

def shortGamma (b γ : ℕ) := 2*γ+5+8*b

def shortLevel (b : ℕ) : ℕ → ℕ
  | 0 => b
  | j+1 => shortGamma b (shortLevel b j)

private theorem shortLevel_mono {b : ℕ} : Monotone (shortLevel b) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [shortLevel]
  unfold shortGamma
  omega

omit [DecidableEq N] in
private theorem guarded_group_pair_count {Y : N} {p : Parse G X} (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (K U : ℕ) (hFit : K+3*U≤R)
    (gs : List (GuardedFrame p Y a.val.toList R pre.length)) (alt : Parse G Y)
    {T Λ₀ d : ℕ} (short : ShortChoice G T)
    (hWin : ∀ g∈gs, pre.length+(K+2*U)*a.val.length≤g.lo ∧
      g.hi≤pre.length+(K+3*U)*a.val.length ∧
      (g.lo-pre.length)%a.val.length=0 ∧ (g.hi-pre.length)%a.val.length=0)
    (hOrdered : gs.Pairwise fun u v => u.hi≤v.lo)
    (hCommon : ∀ g∈gs, paddedReplacement g.frame alt=z.val.toList)
    (hBudget : siteQuota S*(z.val.length+(2*p.height+1)*T)≤Λ₀)
    (hMin : ∀ v : WindowChange p (pre.length+K*a.val.length)
      (pre.length+(K+3*U)*a.val.length) (2*z.val.length+(2*p.height+1)*T), (v.l-pre.length)%a.val.length=0 →
      (v.r-pre.length)%a.val.length=0 → d≤v.imageRank s)
    (hzRank : (ImageReturn.image (s z : WithOne S)).ncard≤d) :
    gs.length≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ₀+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 := by
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let l (i : Fin gs.length) := gs[i.val].copyPos
  let r (i : Fin gs.length) := (gs[i.val].hi-pre.length)/b
  have coords (i : Fin gs.length) : gs[i.val].lo=pre.length+l i*b ∧
      gs[i.val].hi=pre.length+r i*b := by
    obtain ⟨hl,_,hm,hn⟩ := hWin _ (List.getElem_mem i.isLt)
    have h₀ := (Nat.le_add_right pre.length _).trans hl
    refine ⟨gs[i.val].copyPos_eq h₀ hm,?_⟩
    have h₁ := h₀.trans (gs[i.val].lo_lt_hi hb).le
    have eq := Nat.mod_add_div (gs[i.val].hi-pre.length) b
    change (gs[i.val].hi-pre.length)%b=0 at hn
    rw [hn,Nat.zero_add,Nat.mul_comm] at eq
    unfold r
    omega
  have inside (i : Fin gs.length) : K+2*U≤l i ∧ l i+0<r i ∧ r i≤K+3*U := by
    obtain ⟨hl,hr,_,_⟩ := hWin _ (List.getElem_mem i.isLt)
    have h := gs[i.val].lo_lt_hi hb
    rw [(coords i).1] at hl h
    rw [(coords i).2] at hr h
    exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hl) hb,
      Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h),
      Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hr) hb⟩
  refine few_sites_pair_floor s hSub a z idem haz C hZ hR pre post hWord hFit short
    l r (fun _ => 0) inside ?_ ?_ hBudget ?_
  · intro i j hij
    have h := List.pairwise_iff_getElem.mp hOrdered _ _ i.isLt j.isLt hij
    rw [(coords i).2,(coords j).1] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left h) hb
  · intro i
    change ∃ c : ParseChange p (pre.length+l i*b) (pre.length+r i*b), _
    rw [←(coords i).1,←(coords i).2]
    let c := gs[i.val].changeAt alt
    have hc : FreeMonoid.ofList c.factor=z.val := by
      rw [GuardedFrame.changeAt_factor _ _ hb rfl hWord,hCommon _ (List.getElem_mem _),
        FreeMonoid.ofList_toList]
    refine ⟨c,?_,(congrArg FreeMonoid.length hc).le⟩
    simp only [pow_zero,one_mul,hc,TypedLengthDist]
    exact ⟨WordDist.refl _,True.intro,True.intro⟩
  · intro c hL hR
    exact hzRank.trans (hMin c hL hR)

/-- Actual rounds of site selection under a lower bound on all
short aligned changes. A nonempty group supplies its own
replacement; an empty group already satisfies the upper count. -/
private theorem short_pair_window_counts (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T)
    (K U B γ d : ℕ) (hB : 2≤B) (hU : 5≤U) (hFit : K+3*U≤R)
    (hSmall : let P := (2*p.height+1+Fintype.card N)*T
      ∀ k, k+B≤R → ∃ v : CopyChange p pre.length a.val.length k B (γ*P), v.val.imageRank s≤d)
    (hMin : let P := (2*p.height+1+Fintype.card N)*T
      ∀ v : CopyChange p pre.length a.val.length K (3*U)
        (shortGamma a.val.length γ*P), d≤v.val.imageRank s) :
    let b := a.val.length
    let P := (2*p.height+1+Fintype.card N)*T
    let E := 2*((2*p.height+1)*T)+Fintype.card N*T
    ∃ k : ℕ, U-4<(2*Fintype.card N*b^2*k+2*p.height+1)*(B+2) ∧
      k≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
        (5*(nextGamma b (siteQuota S) γ*P)+E+1)^2 := by
  let b := a.val.length
  let H := (2*p.height+1)*T
  let P := (2*p.height+1+Fintype.card N)*T
  let γ' := nextGamma b (siteQuota S) γ
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  have hP : 0<P := Nat.mul_pos (by omega) hT
  have hH : H≤P := by
    have h : H+Fintype.card N*T=P := by simp only [H,P,Nat.add_mul]
    omega
  have hTail : K+2*U+U≤R := by omega
  obtain ⟨Y,gs,hWin,_,hOrd,hCount,hReplace⟩ :=
    select_guarded_frames p C hZ a s hSub idem hR pre post hWord short (K+2*U) U B hTail hU hB
  refine ⟨gs.length,hCount,?_⟩
  by_cases hEmpty : gs=[]
  · simp only [hEmpty,List.length_nil,Nat.zero_le]
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil gs hEmpty
  obtain ⟨k,hk,hLt,hLe⟩ := g.inner_grid hb (hWin g hg).2.2.2.2
  obtain ⟨v,hv⟩ := hSmall k hk
  obtain ⟨alt,z,hz,hzLen,hzLeft,_,hzRank⟩ :=
    g.short_word s a idem short v.val hLt hLe
  have hCommon (g' : GuardedFrame p Y a.val.toList R pre.length) (hg' : g'∈gs) :
      paddedReplacement g'.frame alt=z.val.toList := ((hReplace alt).2.1 g' hg' g hg).trans hz.symm
  have hBudget : siteQuota S*(z.val.length+H)≤γ'*P := short_word_display_budget hP hH hzLen
  have hWin' : ∀ g∈gs, pre.length+(K+2*U)*b≤g.lo ∧ g.hi≤pre.length+(K+3*U)*b ∧
      (g.lo-pre.length)%b=0 ∧ (g.hi-pre.length)%b=0 := by
    intro g hg
    obtain ⟨hl,hr,hm,hmod,_⟩ := hWin g hg
    exact ⟨hl,by simpa only [show K+2*U+U=K+3*U by omega] using hr,hm,hmod⟩
  refine guarded_group_pair_count s hSub a z idem hzLeft C hZ hR pre post hWord K U hFit
    gs alt short hWin' hOrd hCommon hBudget ?_ (hzRank.trans hv)
  intro v vl vr
  have hshort : 2*z.val.length+H≤shortGamma b γ*P := by
    have hbP : b≤b*P := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left b hP
    change z.val.length≤γ*P+2*H+4*b at hzLen
    unfold shortGamma
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 γ P,Nat.mul_assoc 8 b P]
    omega
  let w : CopyChange p pre.length b K (3*U) (shortGamma b γ*P) :=
    CopyChange.weaken ⟨v,vl,vr⟩ (L:=K) (D:=3*U) le_rfl le_rfl hshort
  exact hMin w

private theorem third_sufficient {b r γ N P B : ℕ}
    (hN : 0<N) (hP : 0<P) (hB : 2≤B) :
    5≤(descentMultiplier b r γ*N^2*P^2*B)/3 := by
  let J := 2*(2*b^2*exchangeBudget r γ+3)+2
  have hh : descentMultiplier b r γ*N^2*P^2*B=(J*N^2*P^2*B)*3 := by
    unfold descentMultiplier J
    ac_rfl
  rw [hh,Nat.mul_div_cancel _ (by decide : 0<3)]
  have h0 : 5≤J := by dsimp only [J]; omega
  have h1 : 1≤N^2 := pow_pos hN _
  have h2 : 1≤P^2 := pow_pos hP _
  simpa only [Nat.mul_one] using
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) (show 1≤B by omega)

set_option maxHeartbeats 50000 in
set_option maxRecDepth 160 in
/-- One level of the descent. The outer min is represented by
its universal lower bound; the inner minima by actual witnesses. -/
private theorem short_pair_window_drop (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T)
    (K B γ γmax d : ℕ) (hB : 2≤B)
    (hMax : nextGamma a.val.length (siteQuota S) γ≤γmax)
    (hSmall : let P := (2*p.height+1+Fintype.card N)*T
      ∀ k, k+B≤R → ∃ v : CopyChange p pre.length a.val.length k B (γ*P), v.val.imageRank s≤d) :
    let b := a.val.length
    let P := (2*p.height+1+Fintype.card N)*T
    let B' := descentMultiplier b (siteQuota S) γmax*(Fintype.card N)^2*P^2*B
    K+B'≤R →
    ¬ (∀ v : CopyChange p pre.length b K B' (shortGamma b γ*P), d≤v.val.imageRank s) := by
  let b := a.val.length
  let H := (2*p.height+1)*T
  let n := Fintype.card N
  let P := (2*p.height+1+n)*T
  let E := 2*H+n*T
  let γ' := nextGamma b (siteQuota S) γ
  let B' := descentMultiplier b (siteQuota S) γmax*n^2*P^2*B
  let U := B'/3
  change K+B'≤R → ¬ _
  intro hFit hMin
  change (∀ v : CopyChange p pre.length b K B' (shortGamma b γ*P), d≤v.val.imageRank s) at hMin
  letI : Nonempty N := ⟨X⟩
  have hn : 0<n := Fintype.card_pos
  have hP : 0<P := Nat.mul_pos (by omega) hT
  have hHP : H+n*T=P := by simp only [H,P,Nat.add_mul]
  have hPH : p.height≤P := by
    have hh : 2*p.height+1≤H := by
      dsimp only [H]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*p.height+1) hT
    omega
  have hE : E≤2*P := by dsimp only [E]; omega
  have hU : 5≤U := third_sufficient (b:=b) (r:=siteQuota S) (γ:=γmax) hn hP hB
  have hThird : 3*U≤B' := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self B' 3
  have hFit' : K+3*U≤R := (Nat.add_le_add_left hThird K).trans hFit
  have hFloor : ∀ u : CopyChange p pre.length b K (3*U) (shortGamma b γ*P), d≤u.val.imageRank s :=
    CopyChange.floor_of_super (p:=p) (base:=pre.length) (b:=b) (K:=K)
      (B:=3*U) (D:=B') (cap:=shortGamma b γ*P) (d:=d) s hThird hMin
  obtain ⟨k,hCount,hEx⟩ :=
    short_pair_window_counts p C hZ a s hSub idem hR pre post hWord short hT K U B γ d hB hU hFit' hSmall hFloor
  have hLen : 5*(γ'*P)+E+1≤5*(γmax*P)+E+1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right P hMax)) E) 1
  exact level_budget_contradiction (b:=b) (r:=siteQuota S) (γ:=γmax) (B:=B)
    hn hP hB hPH hE hCount
    (hEx.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLen 2)) _))

/-- Paper 13 Lemma 5.5 via the short-pair descent, with a constant instead
of big-O notation. R can be any positive-period cutoff in the
original power, and the parse may be a non-initial subtree. -/
theorem short_pair_local_period_bound (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T) :
    let P := (2*p.height+1+Fintype.card N)*T
    let ℓ := (possibleImageRanks (s a)).card
    let M := descentMultiplier a.val.length (siteQuota S) (nextGamma a.val.length (siteQuota S) (shortLevel a.val.length ℓ))
    R<2*(M*(Fintype.card N)^2*P^2)^ℓ := by
  classical
  let b := a.val.length
  let n := Fintype.card N
  let P := (2*p.height+1+n)*T
  let ℓ := (possibleImageRanks (s a)).card
  let r := siteQuota S
  let γ := shortLevel b
  let M := descentMultiplier b r (nextGamma b r (γ ℓ))
  let c := M*n^2*P^2
  letI : Nonempty N := ⟨X⟩
  have hn : 0<n := Fintype.card_pos
  have hP : 0<P := Nat.mul_pos (by omega) hT
  have hM : 0<M := descentMultiplier_positive _ _ _
  have hc : 0<c := Nat.mul_pos (Nat.mul_pos hM (pow_pos hn _)) (pow_pos hP _)
  have hγ := shortLevel_mono (b:=b)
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
      have hMax : nextGamma b r (γ t)≤nextGamma b r (γ ℓ) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (hγ (by omega : t≤ℓ)) (4*b)) 3)
      have drop := short_pair_window_drop p C hZ a s hSub idem hR pre post hWord short hT
        k (scale c t) (γ t) (nextGamma b r (γ ℓ)) (d u) h2 hMax small hk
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
theorem short_pair_local_period_cutoff (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {ν R : ℕ} (hCut : (R : WithTop ℕ)=min (ν : WithTop ℕ) (period G.lang a))
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T) :
    let P := (2*p.height+1+Fintype.card N)*T
    let ℓ := (possibleImageRanks (s a)).card
    let M := descentMultiplier a.val.length (siteQuota S) (nextGamma a.val.length (siteQuota S) (shortLevel a.val.length ℓ))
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
  exact short_pair_local_period_bound p C hZ a s hSub idem hρ pre tail h short hT

end P13.OneHole
