import P13.ShortPairLocalPeriod
import P13.MinimalShortChange
import Mathlib.Tactic.Ring

/-! Lemmas "Few sites" and "Local period" of the edition of
24 December 2026. All replacements enter the minimal ideal, where the
image floor of the earlier exchange argument holds automatically. The
period bound is now of the explicit form c*N^2*P^3. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N]
variable {G : BinaryCFG N A} {X Z : N} {p : Parse G X}

/-- Few sites. The common word z has type x=ex in the minimal ideal.
The number of sites is O(N(F+Π)^2), with constants only from |M|. -/
theorem few_sites_minimal_ideal (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
    (a z : PosWord A) (idem : s a*s a=s a) (haz : s a*s z=s z) (hz : s z∈I.carrier)
    (C : ParseContext G X Z) (hZ : Z∈G.initial)
    {R K U T n F : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post) (fit : K+3*U≤R)
    (short : ShortChoice G T) (l r : Fin n → ℕ)
    (inside : ∀ i, K+2*U≤l i ∧ l i<r i ∧ r i≤K+3*U)
    (ordered : ∀ i j, i<j → r i≤l j)
    (sites : ∀ i, ∃ c : ParseChange p (pre.length+l i*a.val.length) (pre.length+r i*a.val.length),
      FreeMonoid.ofList c.factor=z.val)
    (hF : z.val.length≤F) :
    let H := (2*p.height+1)*T
    let n₀ := 2*Fintype.card S+1
    n≤n₀+9*n₀.choose 3*Fintype.card N*
      (5*(n₀*(F+H))+(2*H+Fintype.card N*T)+1)^2 := by
  intro H n₀
  refine few_sites_pair_floor s hSub a z idem haz C hZ hR pre post hWord fit short
    l r (fun _ => 0) inside ordered (F:=F) ?_ le_rfl ?_
  · intro i
    obtain ⟨c,hc⟩ := sites i
    refine ⟨c,?_,?_⟩
    · rw [hc,pow_zero,one_mul]
      exact ⟨WordDist.refl _,rfl,rfl⟩
    · have h := congrArg FreeMonoid.length hc
      change c.factor.length=_ at h
      rw [h]
      exact hF
  · intro c _ _
    exact ImageReturn.minimal_image_le I hz (s c.word)

/-- The constant in the local period bound: it depends only on |w| and |M|. -/
def periodConstant (S : Type*) [Fintype S] (b : ℕ) : ℕ :=
  let q := shortBlocks S b
  let r := siteQuota S
  14+3*((2*b^2*exchangeBudget r (nextGamma b r (q*(1+2*b)))+1)*(4*q+2))

private theorem cubic_budget {b q r γ N P H E U B k : ℕ}
    (hN : 0<N) (hP : 0<P) (hB : B≤4*q*P) (hH : 2*H+1≤P) (hE : E≤2*P)
    (hSites : U-4<(2*N*b^2*k+2*H+1)*(B+2))
    (hCount : k≤r+9*r.choose 3*N*(5*(γ*P)+E+1)^2) :
    U≤4+(2*b^2*exchangeBudget r γ+1)*(4*q+2)*(N^2*P^3) := by
  let M := exchangeBudget r γ
  have hLen : 5*(γ*P)+E+1≤(5*γ+3)*P := by
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have hOne : 1≤N*P^2 := Nat.mul_pos hN (pow_pos hP 2)
  have hSmall : k≤M*(N*P^2) := by
    calc
      _ ≤ r+9*r.choose 3*N*(5*(γ*P)+E+1)^2 := hCount
      _ ≤ r*(N*P^2)+9*r.choose 3*N*((5*γ+3)*P)^2 := by
        apply Nat.add_le_add
        · simpa only [Nat.mul_one] using Nat.mul_le_mul_left r hOne
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLen 2)
      _ = M*(N*P^2) := by
        simp only [M,exchangeBudget]
        ring
  have hNP : P≤N^2*P^2 := by
    have h1 : 1≤N^2 := pow_pos hN 2
    calc
      P = 1*(P*1) := by ring
      _ ≤ N^2*(P*P) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left P hP)
      _ = N^2*P^2 := by ring
  have hFirst : 2*N*b^2*k+2*H+1≤(2*b^2*M+1)*(N^2*P^2) := by
    have h := Nat.mul_le_mul_left (2*N*b^2) hSmall
    have he : 2*N*b^2*(M*(N*P^2))=2*b^2*M*(N^2*P^2) := by ring
    rw [he] at h
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hSecond : B+2≤(4*q+2)*P := by
    rw [Nat.add_mul]
    omega
  have h := hSites.le.trans (Nat.mul_le_mul hFirst hSecond)
  have he : (2*b^2*M+1)*(N^2*P^2)*((4*q+2)*P)=(2*b^2*M+1)*(4*q+2)*(N^2*P^3) := by ring
  rw [he] at h
  change U≤4+(2*b^2*M+1)*(4*q+2)*(N^2*P^3)
  omega

variable [DecidableEq N]

/-- Local period, for a cutoff R at most the least positive period.
With P=(2h+1+N)T the bound is c*N^2*P^3, where c depends only on the
typing and on |w|. -/
theorem minimal_local_period_bound (I : MinimalIdeal S)
    (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hF : FibreCondition I s)
    (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T) :
    R≤periodConstant S a.val.length*
      ((Fintype.card N)^2*((2*p.height+1+Fintype.card N)*T)^3) := by
  classical
  let b := a.val.length
  let n := Fintype.card N
  let H := (2*p.height+1)*T
  let P := (2*p.height+1+n)*T
  let q := shortBlocks S b
  let r := siteQuota S
  let γ := q*(1+2*b)
  let U := R/3
  letI : Nonempty N := ⟨X⟩
  have hn : 0<n := Fintype.card_pos
  have hP : 0<P := Nat.mul_pos (by omega) hT
  have hHP : H+n*T=P := by simp only [H,P,Nat.add_mul]
  have hh : 2*p.height+1≤H := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*p.height+1) hT
  have hX : 1≤n^2*P^3 := Nat.mul_pos (pow_pos hn 2) (pow_pos hP 3)
  have hR3 : R≤3*U+2 := by dsimp only [U]; omega
  change R≤(14+3*((2*b^2*exchangeBudget r (nextGamma b r γ)+1)*(4*q+2)))*(n^2*P^3)
  let J := (2*b^2*exchangeBudget r (nextGamma b r γ)+1)*(4*q+2)
  change R≤(14+3*J)*(n^2*P^3)
  have goal (h : U≤4+J*(n^2*P^3)) : R≤(14+3*J)*(n^2*P^3) := by
    rw [Nat.add_mul,Nat.mul_assoc 3 J]
    omega
  apply goal
  by_cases hU : 5≤U
  · obtain ⟨x₀,hx₀⟩ := I.nonempty
    let d := (ImageReturn.image (x₀ : WithOne S)).ncard
    let B := shortCopies S b H
    have hcap : q*(H+2*b)≤γ*P := by
      have h1 : H+2*b≤(1+2*b)*P := by
        have h2 : 2*b≤2*b*P := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*b) hP
        rw [Nat.add_mul,Nat.one_mul]
        omega
      calc
        _ ≤ q*((1+2*b)*P) := Nat.mul_le_mul_left q h1
        _ = γ*P := (Nat.mul_assoc _ _ _).symm
    have hB : B≤4*q*P := by
      have h1 : H/b+3≤4*P := by
        have := Nat.div_le_self H b
        omega
      calc
        _ = q*(H/b+3) := rfl
        _ ≤ q*(4*P) := Nat.mul_le_mul_left q h1
        _ = _ := by ring
    have hB2 : 2≤B := by
      have hq : 1≤q := Nat.succ_le_succ (Nat.zero_le _)
      have h1 := Nat.mul_le_mul hq (show 3≤H/b+3 from Nat.le_add_left _ _)
      change 1*3≤B at h1
      omega
    obtain ⟨k,hSites,hCount⟩ :=
      short_pair_window_counts p C hZ a s hSub idem hR pre post hWord short hT 0 U B γ d hB2 hU
        (by dsimp only [U]; omega)
        (by
          intro P' k hk
          obtain ⟨w,hw⟩ := short_change_into_minimal_ideal I C hZ s hF hSub a idem hR pre post
            hWord short k hk
          exact ⟨CopyChange.weaken w le_rfl le_rfl hcap,ImageReturn.minimal_image_le I hw x₀⟩)
        (by
          intro P' v
          exact ImageReturn.minimal_image_le I hx₀ (s v.val.word))
    exact cubic_budget (b:=b) (q:=q) (r:=r) (γ:=nextGamma b r γ) (H:=p.height)
      (E:=2*((2*p.height+1)*T)+n*T) (B:=B) (k:=k) hn hP hB
      (by omega) (by change 2*H+n*T≤2*P; omega) hSites hCount
  · omega

/-- The printed cutoff R=min(ν,ρ). -/
theorem minimal_local_period_cutoff (I : MinimalIdeal S)
    (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hF : FibreCondition I s)
    (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {ν R : ℕ} (hCut : (R : WithTop ℕ)=min (ν : WithTop ℕ) (period G.lang a))
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList ν++post)
    {T : ℕ} (short : ShortChoice G T) (hT : 0<T) :
    R≤periodConstant S a.val.length*
      ((Fintype.card N)^2*((2*p.height+1+Fintype.card N)*T)^3) := by
  have hν : R≤ν := WithTop.coe_le_coe.mp (hCut.trans_le (min_le_left _ _))
  have hρ : (R : WithTop ℕ)≤period G.lang a := hCut.trans_le (min_le_right _ _)
  have h : p.yield=pre++powerWord a.val.toList R++(powerWord a.val.toList (ν-R)++post) := by
    have he : powerWord a.val.toList ν=
        powerWord a.val.toList R++powerWord a.val.toList (ν-R) := by
      rw [←powerWord_add,Nat.add_sub_of_le hν]
    rw [hWord,he]
    simp only [List.append_assoc]
  exact minimal_local_period_bound I p C hZ a s hF hSub idem hρ pre _ h short hT

end P13.OneHole
