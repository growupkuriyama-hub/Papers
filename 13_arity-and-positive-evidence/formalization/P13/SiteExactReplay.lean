import P13.LiteralReplay
import P13.PaddedEditReplay
import P13.SiteComplete

namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N}
variable {p : Parse G X} {a : List A} {R base : ℕ}

def locatedEdit (x : Located G) : OriginEdit A :=
  ⟨x.1,x.1+x.width,x.2.word⟩

theorem renderLocated_eq_edits (w : List A) (pick : ℕ→Bool) (xs : List (Located G)) (cursor i : ℕ) :
    renderLocated w pick xs cursor i=renderEdits w pick (xs.map locatedEdit) cursor i := by
  induction xs generalizing cursor i with
  | nil => rfl
  | cons x xs ih => simp only [renderLocated,renderEdits,locatedEdit,List.map_cons,slice,ih]

namespace GuardedFrame

def padding (v : GuardedFrame p Y a R base) (alt : Parse G Y) : Padding A :=
  ⟨locatedEdit (BatchSite.location alt 0 v.frame.site),v.lo,v.hi,
    by
      have h := Nat.add_sub_of_le v.frame.insideLeft
      change v.frame.lo-a.length≤0+v.frame.site.context.prefixWord.length
      unfold FramedSite.lo FramedSite.offset at *
      omega,
    by exact Nat.le_add_right _ _,
    by
      have h := Nat.add_sub_of_le v.frame.insideLeft
      change 0+v.frame.site.context.prefixWord.length+v.frame.site.before.yield.length≤v.frame.hi+a.length
      unfold FramedSite.hi FramedSite.width FramedSite.offset at *
      omega⟩

theorem replacement_from_source (g : GuardedFrame p Y a R base) (alt : Parse G Y)
    {u v : List A} (ha : 0<a.length) (hu : u.length=base)
    (hWord : p.yield=u++powerWord a R++v) :
    let e := g.padding alt
    (e.raw.pad p.yield e.lo e.hi).replacement true=paddedReplacement g.frame alt := by
  let start := g.frame.site.context.prefixWord.length
  let stop := start+g.frame.site.before.yield.length
  have hLeft : g.lo≤start := by simpa only [padding,locatedEdit,BatchSite.location,Nat.zero_add,start] using (g.padding alt).left_le
  have hRight : stop≤g.hi := by simpa only [padding,locatedEdit,BatchSite.location,Nat.zero_add,stop,start] using (g.padding alt).right_le
  have hOld : p.yield=g.frame.site.context.prefixWord++g.frame.site.before.yield++g.frame.site.context.suffixWord :=
    (congrArg (fun t : Parse G X => t.yield) g.frame.site.original).symm.trans
      (g.frame.site.context.plug_yield g.frame.site.before)
  have hPre : p.yield.take start=g.frame.site.context.prefixWord := by
    rw [hOld,List.append_assoc]
    exact List.take_left
  have hPost : p.yield.drop stop=g.frame.site.context.suffixWord := by
    rw [hOld,show stop=(g.frame.site.context.prefixWord++g.frame.site.before.yield).length by
      simp only [stop,start,List.length_append],List.drop_left]
  have hPre' : p.yield.take start=p.yield.take g.lo++slice p.yield g.lo (start-g.lo) := by
    conv_lhs => rw [←Nat.add_sub_of_le hLeft]
    exact List.take_add
  have hPost' := drop_decompose p.yield hRight
  have hs := g.single_spelling ha hu hWord alt
  rw [g.frame.site.context.plug_yield,←hPre,←hPost,hPre',hPost'] at hs
  have hl : (p.yield.take g.lo++(slice p.yield g.lo (start-g.lo)++alt.yield++
      slice p.yield stop (g.hi-stop)))++p.yield.drop g.hi =
      (p.yield.take g.lo++paddedReplacement g.frame alt)++p.yield.drop g.hi := by
    simpa only [List.append_assoc] using hs
  simp only [padding,OriginEdit.pad,locatedEdit,BatchSite.location,Nat.zero_add,Slot.word,Swap.choose]
  change slice p.yield g.lo (start-g.lo)++alt.yield++slice p.yield stop (g.hi-stop)=
    paddedReplacement g.frame alt
  exact List.append_cancel_left (List.append_cancel_right hl)

end GuardedFrame

/-- Arbitrary subsets are replayed as padded literal edits on the
same source. True entries have the same guarded replacement, even
when previous edits have changed the total output length. -/
theorem exact_multi_site_replay (gs : List (GuardedFrame p Y a R base)) (alt : Parse G Y)
    {T : ℕ} (short : ShortChoice G T) (hne : gs≠[])
    (hP : gs.Pairwise (fun u v => u.hi≤v.lo))
    (hEqual : ∀ u∈gs, ∀ v∈gs, u.frame.width=v.frame.width ∧ u.frame.offset%a.length=v.frame.offset%a.length)
    {pre post : List A} (ha : 0<a.length) (hbase : pre.length=base) (hWord : p.yield=pre++powerWord a R++post) :
    (∀ u∈gs, ∀ v∈gs, paddedReplacement u.frame alt=paddedReplacement v.frame alt) ∧
    (∀ g∈gs, (((g.padding alt).raw).pad p.yield g.lo g.hi).replacement true=paddedReplacement g.frame alt) ∧
    ∀ pick : ℕ→Bool, ∃ q : Parse G X,
      q.yield=renderEdits p.yield pick (gs.map fun g => (g.padding alt).raw.pad p.yield g.lo g.hi) 0 0 := by
  have hFramed : (gs.map GuardedFrame.frame).Pairwise (fun u v => u.hi≤v.lo) := by
    apply List.pairwise_map.mpr (hP.imp ?_)
    intro u v h
    exact (Nat.le_add_right _ _).trans (h.trans (Nat.sub_le _ _))
  have hEq : ∀ u∈gs.map GuardedFrame.frame, ∀ v∈gs.map GuardedFrame.frame,
      u.width=v.width ∧ u.offset%a.length=v.offset%a.length := by
    intro u hu v hv
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
    exact hEqual u' hu' v' hv'
  obtain ⟨m,hm,he,hReplay⟩ := replay_padded_group (gs.map GuardedFrame.frame) alt short
    (fun h => hne (List.map_eq_nil_iff.mp h)) hFramed hEq
  refine ⟨fun u hu v hv => he _ (List.mem_map.mpr ⟨u,hu,rfl⟩) _ (List.mem_map.mpr ⟨v,hv,rfl⟩),
    fun g _ => g.replacement_from_source alt ha hbase hWord,?_⟩
  intro pick
  obtain ⟨q,hq⟩ := hReplay pick
  have hr := render_layout (m.compile short).layout pick
  have hSource : (m.compile short).layout.seedWord (fun _ => false) 0=p.yield := by
    rw [←Plan.replaySeeds_yield _,Plan.replaySeeds_all_old,m.compile_original]
  rw [hSource,m.compile_locations,hm,renderLocated_eq_edits] at hr
  let edits := gs.map (fun g => g.padding alt)
  have hSort : edits.Pairwise (fun a b => a.hi≤b.lo) := List.pairwise_map.mpr hP
  have hLit := render_padded_root p.yield pick edits hSort
  simp only [edits,List.map_map,Function.comp_def] at hLit hr
  exact ⟨q,hq.trans (hr.symm.trans hLit)⟩


variable {S : Type*} [Semigroup S]

/-- Paper 13 Lemma 5.5 with the stronger counting inequality and
exact literal simultaneous replay, including the empty selection. -/
theorem sites_with_literal_replay [Fintype N] [DecidableEq N]
    (p : Parse G X) {W : N} (outer : ParseContext G X W) (hW : W∈G.initial)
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
        (∀ u∈gs, ∀ v∈gs, paddedReplacement u.frame alt=paddedReplacement v.frame alt) ∧
        (∀ g∈gs, (((g.padding alt).raw).pad p.yield g.lo g.hi).replacement true=paddedReplacement g.frame alt) ∧
        ∀ pick : ℕ→Bool, ∃ q : Parse G X,
          q.yield=renderEdits p.yield pick (gs.map fun g => (g.padding alt).raw.pad p.yield g.lo g.hi) 0 0 := by
  obtain ⟨Y,gs,hLoc,hEq,hDis,hSize,_⟩ :=
    select_guarded_frames p outer hW a s hSub idem hR pre post hWord short K U B hFit hU hB
  refine ⟨Y,gs,hLoc,hEq,hDis,hSize,?_⟩
  intro alt
  by_cases h : gs=[]
  · subst gs
    exact ⟨by simp,by simp,fun _ => ⟨p,rfl⟩⟩
  · have ha : 0<a.val.toList.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
    exact exact_multi_site_replay gs alt short h hDis (fun u hu v hv => (hEq u hu v hv).2) ha rfl hWord

end P13.OneHole
