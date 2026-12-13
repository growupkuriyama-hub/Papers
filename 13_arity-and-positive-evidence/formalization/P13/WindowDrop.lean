import P13.CopyChange
import P13.SiteComplete

/-! The contradiction between a short-change minimum in every
small window and a higher (or equal) minimum in a large window. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N] [DecidableEq N]
variable {G : BinaryCFG N A} {X Z : N}

/-- Actual rounds of site selection under a lower bound on all
short aligned changes. A nonempty group supplies its own
replacement; an empty group already satisfies the upper count. -/
theorem window_counts (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T)
    (K U B γ d : ℕ) (hB : 2≤B) (hU : 5≤U) (hFit : K+3*U≤R)
    (hSmall : let P := (2*p.height+1+Fintype.card N)*T
      ∀ k, k+B≤R → ∃ v : CopyChange p pre.length a.val.length k B (γ*P), v.val.imageRank s≤d)
    (hMin : let P := (2*p.height+1+Fintype.card N)*T
      ∀ v : CopyChange p pre.length a.val.length K (3*U)
        (nextGamma a.val.length (siteQuota S) γ*P), d≤v.val.imageRank s) :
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
  exact guarded_group_bound s hSub a z idem hzLeft C hZ hR pre post hWord K U hFit
    gs alt short hWin' hOrd hCommon hBudget (fun u hl hr => hMin ⟨u,hl,hr⟩) (hzRank.trans hv)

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
theorem window_drop (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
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
    ¬ (∀ v : CopyChange p pre.length b K B' (nextGamma b (siteQuota S) γ*P), d≤v.val.imageRank s) := by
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
  change (∀ v : CopyChange p pre.length b K B' (γ'*P), d≤v.val.imageRank s) at hMin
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
  have hFloor : ∀ u : CopyChange p pre.length b K (3*U) (γ'*P), d≤u.val.imageRank s :=
    CopyChange.floor_of_super (p:=p) (base:=pre.length) (b:=b) (K:=K)
      (B:=3*U) (D:=B') (cap:=γ'*P) (d:=d) s hThird hMin
  obtain ⟨k,hCount,hEx⟩ :=
    window_counts p C hZ a s hSub idem hR pre post hWord short hT K U B γ d hB hU hFit' hSmall hFloor
  have hLen : 5*(γ'*P)+E+1≤5*(γmax*P)+E+1 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right P hMax)) E) 1
  exact level_budget_contradiction (b:=b) (r:=siteQuota S) (γ:=γmax) (B:=B)
    hn hP hB hPH hE hCount
    (hEx.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLen 2)) _))

end P13.OneHole
