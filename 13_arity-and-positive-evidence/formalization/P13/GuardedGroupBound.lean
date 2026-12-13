import P13.RankedGuardedGroup

/-! The actual sites and all three exchange hypotheses can now
be combined. The only still external input about the middle
change is the single common short replacement, constructed
later from a smaller-window minimum. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] [Fintype N]
variable {G : BinaryCFG N A} {X Y Z : N} {p : Parse G X}

theorem guarded_group_bound (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s)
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
      (pre.length+(K+3*U)*a.val.length) Λ₀, (v.l-pre.length)%a.val.length=0 →
      (v.r-pre.length)%a.val.length=0 → d≤v.imageRank s)
    (hzRank : (ImageReturn.image (s z : WithOne S)).ncard≤d) :
    gs.length≤siteQuota S+9*(siteQuota S).choose 3*Fintype.card N*
      (5*Λ₀+(2*((2*p.height+1)*T)+Fintype.card N*T)+1)^2 := by
  let q : Fin gs.length → ℕ := fun i => gs[i.val].copyPos
  let b := a.val.length
  have hBounds : ∀ g∈gs, pre.length+(K+2*U)*b≤g.lo ∧
      g.hi≤pre.length+(K+3*U)*b ∧ (g.lo-pre.length)%b=0 :=
    fun g hg => ⟨(hWin g hg).1,(hWin g hg).2.1,(hWin g hg).2.2.1⟩
  obtain ⟨hMono,hSpan,hPowers,hContext⟩ :=
    exchange_ac p C hZ a s hSub idem hR pre post hWord K U hFit gs alt short hBounds hOrdered
  have hHi : pre.length+(K+3*U)*b≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b hFit) _).trans (Nat.le_add_right _ _)
  have hLarge : ∀ g∈gs, max (pre.length+K*b) pre.length≤g.lo ∧
      g.hi≤pre.length+(K+3*U)*b ∧ (g.lo-pre.length)%b=0 ∧ (g.hi-pre.length)%b=0 := by
    intro g hg
    obtain ⟨hl,hr,h₁,h₂⟩ := hWin g hg
    exact ⟨max_le ((Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_add_right K _)) _).trans hl)
      ((Nat.le_add_right _ _).trans hl),hr,h₁,h₂⟩
  refine exchange_bound s hSub a z idem haz q hMono U Λ₀ _ hSpan hPowers ?_ ?_
  · intro f
    exact ranked_guarded_display s a z hWord gs alt hCommon hOrdered C hZ short
      hLarge hHi hBudget hMin hzRank q (fun _ => rfl) hMono f
  · intro i j hij
    obtain ⟨l,r,hl,hm⟩ := hContext i j hij
    rw [hCommon _ (List.getElem_mem j.isLt),FreeMonoid.ofList_toList] at hm
    exact ⟨l,r,hl,by simpa only [q,mul_assoc] using hm⟩

end P13.OneHole
