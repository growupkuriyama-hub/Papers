import P13.SiteFrames
import P13.PaddedSiteSelection

/-! End-to-end site selection over a real copy window. The chosen
grammar label is shared, the protected factors spell the actual
grafts, and simultaneous replacements use a certified replay. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S]

theorem select_guarded_frames [Fintype N] [DecidableEq N]
    {X : N} (p : Parse G X) {W : N} (outer : ParseContext G X W) (hW : W∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (K U B : ℕ)
    (hFit : K+U≤R) (hU : 5≤U) (hB : 2≤B) :
    let b := a.val.length
    ∃ (Y : N) (gs : List (GuardedFrame p Y a.val.toList R pre.length)),
      (∀ w∈gs, pre.length+K*b≤w.lo ∧ w.hi≤pre.length+(K+U)*b ∧
        (w.lo-pre.length)%b=0 ∧ (w.hi-pre.length)%b=0 ∧ b*(B+2)≤w.frame.width) ∧
      (∀ u∈gs, ∀ v∈gs, u.hi-u.lo=v.hi-v.lo ∧ u.frame.width=v.frame.width ∧
        u.frame.offset%b=v.frame.offset%b) ∧
      gs.Pairwise (fun u v => u.hi≤v.lo) ∧
      U-4 < (2*Fintype.card N*b^2*gs.length+2*p.height+1)*(B+2) ∧
      ∀ alt : Parse G Y,
        (∀ w∈gs, (w.frame.site.context.plug alt).yield =
          p.yield.take w.lo++paddedReplacement w.frame alt++p.yield.drop w.hi) ∧
        (∀ u∈gs, ∀ v∈gs, paddedReplacement u.frame alt=paddedReplacement v.frame alt) ∧
        (gs≠[] → ∃ m : Mark G p,
          m.locations 0=(gs.map fun g => BatchSite.location alt 0 g.frame.site) ∧
          ∀ pick : ℕ→Bool, ∃ q : Parse G X,
            q.yield=(m.compile short).layout.mixedWord (fun _ => false) pick 0) := by
  classical
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  obtain ⟨ys,hMargin,hKey,hDisj,hCount⟩ :=
    select_padded_sites p outer hW a s hSub idem hR pre post hWord short K U B hFit hU hB
  have hLabels : ∃ Y, ∀ w∈ys, w.label=Y := by
    by_cases hn : ys=[]
    · refine ⟨X,?_⟩
      simp [hn]
    · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil ys hn
      exact ⟨w.label,fun v hv => (hKey v hv w hw).1⟩
  obtain ⟨Y,hLabel⟩ := hLabels
  have hFrames (w : {v // v∈ys}) :
      ∃ g : GuardedFrame p Y a.val.toList R pre.length,
        g.frame.offset=w.val.start-pre.length ∧ g.frame.width=w.val.width ∧
        g.lo=pre.length+w.val.lotLo pre.length b ∧
        g.hi=pre.length+w.val.lotHi pre.length b := by
    obtain ⟨_,_,_,_,_,_,hStart,hLeft,hRight⟩ := hMargin w.val w.property
    exact WideFork.guarded (a:=a.val.toList) (R:=R) w.val (hLabel w.val w.property) hb hStart hLeft hRight
  choose frame hFrame using hFrames
  let gs := ys.attach.map frame
  have hLen : gs.length=ys.length := by simp [gs]
  have hBound (g : GuardedFrame p Y a.val.toList R pre.length) (hg : g∈gs) :
      pre.length+K*b≤g.lo ∧ g.hi≤pre.length+(K+U)*b ∧
      (g.lo-pre.length)%b=0 ∧ (g.hi-pre.length)%b=0 ∧ b*(B+2)≤g.frame.width := by
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨_,hw,hlo,hhi⟩ := hFrame w
    obtain ⟨hl,_,_,hr,hmod₁,hmod₂,_,_,_⟩ := hMargin w.val w.property
    rw [hlo,hhi,hw,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    exact ⟨Nat.add_le_add_left hl _,Nat.add_le_add_left hr _,hmod₁,hmod₂,w.val.wide⟩
  have hEqual (u : GuardedFrame p Y a.val.toList R pre.length) (hu : u∈gs)
      (v : GuardedFrame p Y a.val.toList R pre.length) (hv : v∈gs) :
      u.hi-u.lo=v.hi-v.lo ∧ u.frame.width=v.frame.width ∧ u.frame.offset%b=v.frame.offset%b := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hoX,hwX,hlX,hhX⟩ := hFrame x
    obtain ⟨hoY,hwY,hlY,hhY⟩ := hFrame y
    obtain ⟨_,hw,hs,hPad⟩ := hKey x.val x.property y.val y.property
    rw [hoX,hoY,hwX,hwY,hlX,hlY,hhX,hhY,Nat.add_sub_add_left,Nat.add_sub_add_left]
    exact ⟨hPad,hw,hs⟩
  have hOrdered : gs.Pairwise (fun u v => u.hi≤v.lo) := by
    have hg : (ys.attach.map (fun x => x.val)).Pairwise
        (fun u v : WideFork p (b*(B+2)) => u.lotHi pre.length b≤v.lotLo pre.length b) := by
      have hm : ys.attach.map (fun x => x.val)=ys :=
        (List.attach_map_val (l:=ys) (f:=id)).trans (List.map_id ys)
      rw [hm]
      exact hDisj
    apply List.pairwise_map.mpr ((List.pairwise_map.mp hg).imp ?_)
    intro u v h
    rw [(hFrame u).2.2.2,(hFrame v).2.2.1]
    exact Nat.add_le_add_left h _
  refine ⟨Y,gs,hBound,hEqual,hOrdered,by rwa [hLen],?_⟩
  intro alt
  refine ⟨fun w _ => w.single_spelling hb rfl hWord alt,?_,?_⟩
  · intro u hu v hv
    exact paddedReplacement_eq u.frame v.frame (hEqual u hu v hv).2.1 (hEqual u hu v hv).2.2 alt
  · intro hne
    have hFrameOrdered : (gs.map GuardedFrame.frame).Pairwise (fun u v => u.hi≤v.lo) := by
      apply List.pairwise_map.mpr (hOrdered.imp ?_)
      intro u v hu
      exact (Nat.le_add_right _ _).trans (hu.trans (Nat.sub_le _ _))
    have he : ∀ u∈gs.map GuardedFrame.frame, ∀ v∈gs.map GuardedFrame.frame,
        u.width=v.width ∧ u.offset%b=v.offset%b := by
      intro u hu v hv
      obtain ⟨u',hu',he₁⟩ := List.mem_map.mp hu
      obtain ⟨v',hv',he₂⟩ := List.mem_map.mp hv
      subst u
      subst v
      exact (hEqual u' hu' v' hv').2
    obtain ⟨m,hm,_,hReplay⟩ := replay_padded_group (gs.map GuardedFrame.frame) alt short
      (fun h => hne (List.map_eq_nil_iff.mp h)) hFrameOrdered he
    exact ⟨m,hm.trans (by simp only [List.map_map,Function.comp_def]),hReplay⟩

end P13.OneHole
