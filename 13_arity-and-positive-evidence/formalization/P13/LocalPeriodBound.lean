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
  have ranks (t : ℕ) (h : scale c t≤R) :
      ∃ d ∈ possibleImageRanks (s a),
        (∀ k, k+scale c t≤R → ∃ v : CopyChange p pre.length b k (scale c t) (γ t*P),
          v.val.imageRank s≤d) ∧
        (∃ k, k+scale c t≤R ∧ ∀ v : CopyChange p pre.length b k (scale c t) (γ t*P),
          d≤v.val.imageRank s) := by
    have hB : 0<scale c t := Nat.mul_pos (by decide) (pow_pos hc _)
    have hb : b≤γ t := hγ (Nat.zero_le _)
    have hp : γ t≤γ t*P := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (γ t) hP
    exact max_window_rank a s pre post hWord h hB (hb.trans hp)
  choose d hd using ranks
  let δ (t : ℕ) : ℕ := if h : scale c t≤R then d t h else 0
  apply local_period_of_strict_descent (e:=s a) hc δ
  · intro t _ ht
    simpa only [δ,dif_pos ht] using (hd t ht).1
  · intro t ht hNext
    have hPrev := (scale_mono hc (Nat.le_succ t)).trans hNext
    obtain ⟨k,hk,hMin⟩ := (hd (t+1) hNext).2.2
    simp only [δ,dif_pos hPrev,dif_pos hNext]
    by_contra hLe
    have h2 : 2≤scale c t := by simpa only [scale_zero] using scale_mono hc (Nat.zero_le t)
    have hBig : k+M*n^2*P^2*scale c t≤R := by rwa [scale_succ] at hk
    exact window_drop p C hZ a s hSub idem hR pre post hWord short hT
      k (scale c t) (γ t) (γ ℓ) (d t hPrev) h2 (hγ (Nat.succ_le_of_lt ht))
      (hd t hPrev).2.1 hBig (by
        intro v
        have hEq : scale c (t+1)=M*n^2*P^2*scale c t := scale_succ c t
        rw [hEq] at hMin
        exact (Nat.le_of_not_gt hLe).trans (hMin v))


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
