import P13.ExchangeDisplayWitness
import P13.ExchangeAC

/-! A display plan built from a subsequence of the actual guarded
sites. Every gap is shortened in situ in the one original parse. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {R base : ℕ}

theorem plan_of_guarded_group (gs : List (GuardedFrame p Y a R base)) (n : ℕ)
    (hLen : gs.length=n+1) (hOrder : gs.Pairwise fun u v => u.hi≤v.lo)
    (alt : Parse G Y) (z : PosWord A)
    (hCommon : ∀ g∈gs, paddedReplacement g.frame alt=z.val.toList)
    {T : ℕ} (short : ShortChoice G T) {pre post : List A} (ha : 0<a.length)
    (hbase : pre.length=base) (hWord : p.yield=pre++powerWord a R++post) :
    ∃ P : DisplayPlan p z.val n,
      (∀ i : Fin (n+1), P.left i.val=(gs[i.val]'(by rw [hLen]; exact i.isLt)).lo ∧
        P.right i.val=(gs[i.val]'(by rw [hLen]; exact i.isLt)).hi) ∧
      ∀ i<n, (P.middle i).length≤(2*p.height+1)*T := by
  classical
  have hNE : gs≠[] := by
    intro h
    rw [h,List.length_nil] at hLen
    omega
  let first := gs.head hNE
  let siteAt (i : ℕ) : GuardedFrame p Y a R base := if h : i<gs.length then gs[i]'h else first
  have hAt (i : ℕ) (hi : i≤n) : siteAt i=gs[i]'(by omega) := dif_pos (by omega)
  have hMem (i : ℕ) (hi : i≤n) : siteAt i∈gs := by
    rw [hAt i hi]
    exact List.getElem_mem _
  have hFit (i : ℕ) (hi : i≤n) : (siteAt i).hi≤p.yield.length := by
    have hr := (siteAt i).rightGuard
    simp only [GuardedFrame.hi,FramedSite.hi,hWord,List.length_append,powerWord_length,hbase]
    omega
  have hGapOrd (i : ℕ) (hi : i<n) : (siteAt i).hi≤(siteAt (i+1)).lo := by
    rw [hAt i hi.le,hAt (i+1) (by omega)]
    exact List.pairwise_iff_getElem.mp hOrder _ _ (by omega) (by omega) (by omega)
  choose gap hGap using (fun i (hi : i<n) => ParseChange.factor_short p short (hGapOrd i hi)
    (by have h := hFit (i+1) (by omega); have hw := (siteAt (i+1)).lo_lt_hi ha; omega))
  let middle (i : ℕ) : Word A := if h : i<n then FreeMonoid.ofList (gap i h).factor else 1
  refine ⟨⟨fun i => (siteAt i).lo,fun i => (siteAt i).hi,fun i _ => (siteAt i).changeAt alt,
    gap,middle,?_,?_,fun i _ => ((siteAt i).lo_lt_hi ha).le,hGapOrd⟩,?_,?_⟩
  · intro i hi
    rw [(siteAt i).changeAt_factor alt ha hbase hWord,hCommon _ (hMem i hi),FreeMonoid.ofList_toList]
  · intro i hi
    simp only [middle,dif_pos hi]
  · intro i
    change (siteAt i.val).lo = _ ∧ (siteAt i.val).hi = _
    rw [hAt i.val (by omega)]
    exact ⟨rfl,rfl⟩
  · intro i hi
    simp only [middle,dif_pos hi]
    exact hGap i hi

end P13.OneHole
