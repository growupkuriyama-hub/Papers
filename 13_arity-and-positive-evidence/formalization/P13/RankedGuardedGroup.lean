import P13.GuardedDisplayPlan

/-! Selecting a sub-group does not change any original coordinate.
The rank premise is used only at grid-aligned endpoints, as in
the manuscript, not for changes on arbitrary substrings. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S]
variable {G : BinaryCFG N A} {X Y : N} {p : Parse G X}

theorem ranked_guarded_display (s : PosWord A →ₙ* S) (a z : PosWord A)
    {pre post : List A} {R : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (gs : List (GuardedFrame p Y a.val.toList R pre.length)) (alt : Parse G Y)
    (hCommon : ∀ g∈gs, paddedReplacement g.frame alt=z.val.toList)
    (hOrdered : gs.Pairwise fun u v => u.hi≤v.lo)
    {Z : N} (C : ParseContext G X Z) (hZ : Z∈G.initial) {T : ℕ} (short : ShortChoice G T)
    {lo hi Λ₀ d : ℕ}
    (hWin : ∀ g∈gs, max lo pre.length≤g.lo ∧ g.hi≤hi ∧
      (g.lo-pre.length)%a.val.length=0 ∧ (g.hi-pre.length)%a.val.length=0)
    (hHiFit : hi≤p.yield.length)
    (hBudget : siteQuota S*(z.val.length+(2*p.height+1)*T)≤Λ₀)
    (hMin : ∀ v : WindowChange p lo hi Λ₀, (v.l-pre.length)%a.val.length=0 →
      (v.r-pre.length)%a.val.length=0 → d≤v.imageRank s)
    (hzRank : (ImageReturn.image (s z : WithOne S)).ncard≤d)
    (q : Fin gs.length → ℕ) (hq : ∀ i, q i=gs[i.val].copyPos) (hMono : StrictMono q)
    (f : Fin (siteQuota S) ↪o Fin gs.length) :
    Nonempty (DisplayWitness s a z q Λ₀ f G.lang) := by
  classical
  have ha : 0<a.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  let sub := List.ofFn (fun i : Fin (siteQuota S) => gs[(f i).val])
  let n := siteQuota S-1
  have hQ : 0<siteQuota S := by unfold siteQuota; omega
  have hN : n+1=siteQuota S := by dsimp [n]; omega
  have hLen : sub.length=n+1 := by simp only [sub,List.length_ofFn,hN]
  have hSubMem : ∀ g∈sub, g∈gs := by
    intro g hg
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hg
    rw [←hi]
    exact List.getElem_mem _
  have hsOrder : sub.Pairwise (fun u v => u.hi≤v.lo) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [sub,List.getElem_ofFn]
    exact List.pairwise_iff_getElem.mp hOrdered _ _ _ _ (f.strictMono (show
      (⟨i,by simpa [sub] using hi⟩ : Fin (siteQuota S)) < ⟨j,by simpa [sub] using hj⟩ from hij))
  obtain ⟨P,hCoords,hGap⟩ := plan_of_guarded_group sub n hLen hsOrder alt z
    (fun g hg => hCommon g (hSubMem g hg)) short ha rfl hWord
  have hAt (i : Fin (siteQuota S)) : P.left i.val=gs[(f i).val].lo ∧ P.right i.val=gs[(f i).val].hi := by
    have h := hCoords (Fin.cast hN.symm i)
    simpa only [sub,List.getElem_ofFn,Fin.coe_cast,Fin.cast_eq_self] using h
  have hLow (i : Fin (siteQuota S)) := hWin _ (List.getElem_mem (f i).isLt)
  have hLeft (i : Fin (siteQuota S)) : P.left i.val=pre.length+q (f i)*a.val.length := by
    rw [(hAt i).1,hq]
    exact gs[(f i).val].copyPos_eq ((le_max_right _ _).trans (hLow i).1) (hLow i).2.2.1
  have hFit (i : Fin (siteQuota S)) : q (f i)≤R := by
    have hright := gs[(f i).val].rightGuard
    have hleft := gs[(f i).val].lo_lt_hi ha
    have hBound : gs[(f i).val].hi≤pre.length+R*a.val.length := by
      simp only [GuardedFrame.hi,FramedSite.hi,FreeMonoid.length]
      omega
    rw [←(hAt i).1,hLeft] at hleft
    have hMul := Nat.le_of_add_le_add_left (hleft.le.trans hBound)
    exact Nat.le_of_mul_le_mul_right hMul ha
  have index (i : ℕ) (hi : i≤n) : i<siteQuota S := by omega
  have hSite (i : ℕ) (hi : i≤n) : P.left i<P.right i := by
    let j : Fin (siteQuota S) := ⟨i,index i hi⟩
    exact (hAt j).1 ▸ (hAt j).2 ▸ gs[(f j).val].lo_lt_hi ha
  let first : Fin (siteQuota S) := ⟨0,hQ⟩
  have hLo : lo≤P.left 0 := by
    rw [(hAt first).1]
    exact (le_max_left _ _).trans (hLow first).1
  let last : Fin (siteQuota S) := ⟨n,index n le_rfl⟩
  have hHi : P.right n≤hi := by
    rw [(hAt last).2]
    exact (hLow last).2.1
  have hLG : (P.left 0-pre.length)%a.val.length=0 := by
    rw [(hAt first).1]
    exact (hLow first).2.2.1
  have hRG (i : ℕ) (hi : i≤n) : (P.right i-pre.length)%a.val.length=0 := by
    let j : Fin (siteQuota S) := ⟨i,index i hi⟩
    rw [(hAt j).2]
    exact (hLow j).2.2.2
  have hDisp := displayed_len_bound z.val (P.subgaps 0 n) ((2*p.height+1)*T) (by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    have hn := List.mem_range'.mp hi
    exact hGap i (by omega))
  have hl : (P.subgaps 0 n).length=n := by simp [DisplayPlan.subgaps]
  rw [hl,hN] at hDisp
  exact display_witness_from_plan s a z q f hMono short C hZ hWord P hLeft hFit hSite
    hLo hHi hHiFit (hDisp.trans hBudget) (fun i => (i-pre.length)%a.val.length=0)
    hLG hRG hMin hzRank

end P13.OneHole
