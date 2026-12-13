import P11.CFGProtectedFringes
import P11.LocalPeriodAlignedInterior

/-! At one actual aligned site, protect both old literal fringes
while keeping the proposed new derivation at its original label. -/

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

def startRaw (v : FramedSite p Y a copies base) : ℕ := v.site.context.prefixWord.length

def endRaw (v : FramedSite p Y a copies base) : ℕ :=
  v.startRaw+v.site.before.yield.length

def fringePositions (v : FramedSite p Y a copies base) : List ℕ :=
  List.range' v.lo v.paddedLeft ++ List.range' v.endRaw v.paddedRight

theorem raw_start_eq (v : FramedSite p Y a copies base) : v.lo+v.paddedLeft=v.startRaw := by
  have hl : v.paddedLeft≤v.offset := Nat.mod_le _ _
  have he : base+v.offset=v.startRaw := Nat.add_sub_of_le v.insideLeft
  unfold lo
  omega

theorem raw_end_eq (v : FramedSite p Y a copies base) : v.endRaw+v.paddedRight=v.hi := by
  have he : base+v.offset=v.startRaw := Nat.add_sub_of_le v.insideLeft
  unfold hi endRaw width
  omega

theorem fringe_position (v : FramedSite p Y a copies base) {i : ℕ}
    (h : i∈v.fringePositions) :
    v.lo ≤ i ∧ i < v.hi ∧ (i+1 ≤ v.startRaw ∨ v.endRaw ≤ i) := by
  have hs := v.raw_start_eq
  have he := v.raw_end_eq
  have hr : v.startRaw≤v.endRaw := by unfold endRaw; omega
  simp only [fringePositions,List.mem_append,List.mem_range'_1,hs,he] at h
  rcases h with ⟨hl,hh⟩ | ⟨hl,hh⟩
  · exact ⟨hl,by omega,Or.inl (by omega)⟩
  · exact ⟨by omega,hh,Or.inr hl⟩

theorem fringe_sorted (v : FramedSite p Y a copies base) :
    v.fringePositions.Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_lt_range' _,List.pairwise_lt_range' _,?_⟩
  intro i hi j hj
  have hi' := (List.mem_range'_1.mp hi).2
  have hj' := (List.mem_range'_1.mp hj).1
  rw [v.raw_start_eq] at hi'
  exact hi'.trans_le (show v.startRaw≤j by unfold endRaw at hj'; omega)

theorem hi_bounded (v : FramedSite p Y a copies base) {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post) :
    v.hi≤p.yield.length := by
  have hi := v.insideRight
  change v.offset+v.width+v.paddedRight≤(powerWord a copies).length at hi
  rw [hp,List.length_append,List.length_append,hb,FramedSite.hi]
  omega

private theorem cast_locations {u v : Parse G X} (h : u=v) (m : Mark G u) (i : ℕ) :
    (cast (congrArg (fun q : Parse G X => Mark G q) h) m).locations i = m.locations i := by
  cases h
  rfl

private theorem site_location_eq (v : FramedSite p Y a copies base) (alt : Parse G Y) :
    (v.site.location alt 0).1=v.startRaw ∧ (v.site.location alt 0).width=v.site.before.yield.length := by
  exact ⟨by simp [BatchSite.location,startRaw],rfl⟩

/-- Build one marked replacement together with its protected leaves.
Every marked slot (raw or identity) stays in this aligned span, so
plans from disjoint spans can subsequently be merged. -/
theorem protect (v : FramedSite p Y a copies base) {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (alt : Parse G Y) :
    ∃ (m : Mark G p) (extras : List (Located G)),
      extras.map Prod.fst=v.fringePositions ∧
      (∀ z∈extras, z.width=1 ∧ z.2.word true=z.2.word false) ∧
      (∀ z, z∈m.locations 0 ↔ z=v.site.location alt 0 ∨ z∈extras) ∧
      ∀ z∈m.locations 0, v.lo≤z.1 ∧ z.1+z.width≤v.hi := by
  have hSite : ∃ one : Mark G p, one.locations 0=[v.site.location alt 0] := by
    let x := v.site
    let m := Mark.locate x.before alt x.context
    refine ⟨cast (congrArg (fun q : Parse G X => Mark G q) x.original) m,?_⟩
    rw [cast_locations x.original m 0]
    exact Mark.locate_exact x.context x.before alt 0
  obtain ⟨one,hOne⟩ := hSite
  have hHi := v.hi_bounded hb hp
  obtain ⟨m,ex,he,hword,hm⟩ := one.protect_positions v.fringePositions v.fringe_sorted
    (fun i hi => (v.fringe_position hi).2.1.trans_le hHi) (by
      intro i hi x hx
      rw [hOne] at hx
      obtain rfl := List.mem_singleton.mp hx
      simp only [(v.site_location_eq alt).1,(v.site_location_eq alt).2]
      change v.endRaw ≤ i ∨ i+1 ≤ v.startRaw
      exact (v.fringe_position hi).2.2.symm)
  refine ⟨m,ex,he,hword,?_,?_⟩
  · intro z
    rw [hm,hOne,List.mem_singleton]
  · intro z hz
    rcases (hm z).mp hz with hz | hz
    · rw [hOne] at hz
      obtain rfl := List.mem_singleton.mp hz
      simp only [(v.site_location_eq alt).1,(v.site_location_eq alt).2]
      change v.lo≤v.startRaw ∧ v.endRaw≤v.hi
      have := v.raw_start_eq
      have := v.raw_end_eq
      omega
    · have hx : z.1∈v.fringePositions := by rw [← he]; exact List.mem_map.mpr ⟨z,hz,rfl⟩
      have hh := v.fringe_position hx
      have hw := (hword _ hz).1
      exact ⟨hh.1,by omega⟩


/-- Protect all fringes simultaneously while retaining the one
common alternative at each raw subtree. All these selections are
actual occurrences of the same original parse. -/
theorem protect_group {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (alt : Parse G Y) (sites : List (FramedSite p Y a copies base))
    (hne : sites≠[]) (hdis : sites.Pairwise (fun x y => x.hi≤y.lo)) :
    ∃ m : Mark G p,
      (∀ v∈sites, v.site.location alt 0∈m.locations 0) ∧
      (∀ v∈sites, ∀ i∈v.fringePositions, ∃ z ∈ m.locations 0,
        z.1=i ∧ z.width=1 ∧ z.2.word true=z.2.word false) ∧
      (∀ z∈m.locations 0, ∃ v∈sites, v.lo≤z.1 ∧ z.1+z.width≤v.hi) := by
  induction sites with
  | nil => exact (hne rfl).elim
  | cons v vs ih =>
    obtain ⟨mv,ex,he,hword,hm,hbounds⟩ := v.protect hb hp alt
    have hmain : v.site.location alt 0∈mv.locations 0 := (hm _).mpr (Or.inl rfl)
    have hfr (i : ℕ) (hi : i∈v.fringePositions) :
        ∃ z∈mv.locations 0, z.1=i ∧ z.width=1 ∧ z.2.word true=z.2.word false := by
      rw [← he] at hi
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
      exact ⟨z,(hm _).mpr (Or.inr hz),rfl,hword _ hz⟩
    by_cases hv : vs=[]
    · subst vs
      refine ⟨mv,?_,?_,?_⟩
      · intro x hx; obtain rfl := List.mem_singleton.mp hx; exact hmain
      · intro x hx; obtain rfl := List.mem_singleton.mp hx; exact hfr
      · intro z hz; exact ⟨v,List.mem_cons_self,hbounds z hz⟩
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hdis
    obtain ⟨m,hm₁,hm₂,hm₃⟩ := ih hv h₂
    obtain ⟨q,hq⟩ := Mark.merge_locations mv m 0 (by
      intro x hx y hy
      obtain ⟨w,hw,hlo,_⟩ := hm₃ y hy
      exact Or.inl ((hbounds x hx).2.trans ((h₁ _ hw).trans hlo)))
    refine ⟨q,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hq _).mpr (Or.inl hmain)
      · exact (hq _).mpr (Or.inr (hm₁ _ hx))
    · intro x hx i hi
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨z,hz,hl⟩ := hfr _ hi
        exact ⟨z,(hq _).mpr (Or.inl hz),hl⟩
      · obtain ⟨z,hz,hl⟩ := hm₂ _ hx _ hi
        exact ⟨z,(hq _).mpr (Or.inr hz),hl⟩
    · intro z hz
      rcases (hq _).mp hz with hz | hz
      · exact ⟨v,List.mem_cons_self,hbounds z hz⟩
      · obtain ⟨w,hw,hl⟩ := hm₃ _ hz
        exact ⟨w,List.mem_cons_of_mem _ hw,hl⟩

/-- The actual mark plan has a marked start and end on each aligned
boundary, even if one of the two fringe words is empty. -/
theorem protect_group_boundaries {pre post : List A}
    (hb : pre.length=base) (hp : p.yield=pre++powerWord a copies++post)
    (alt : Parse G Y) (sites : List (FramedSite p Y a copies base))
    (hne : sites≠[]) (hdis : sites.Pairwise (fun x y => x.hi≤y.lo)) :
    ∃ m : Mark G p,
      (∀ v∈sites, v.site.location alt 0∈m.locations 0) ∧
      (∀ v∈sites, ∀ i∈v.fringePositions, ∃ z ∈ m.locations 0,
        z.1=i ∧ z.width=1 ∧ z.2.word true=z.2.word false) ∧
      (∀ z∈m.locations 0, ∃ v∈sites, v.lo≤z.1 ∧ z.1+z.width≤v.hi) ∧
      ∀ v∈sites, (∃ l ∈ m.locations 0, l.1=v.lo) ∧
        ∃ r ∈ m.locations 0, r.1+r.width=v.hi := by
  obtain ⟨m,hm,hfr,hloc⟩ := protect_group hb hp alt sites hne hdis
  refine ⟨m,hm,hfr,hloc,?_⟩
  intro v hv
  have hs := v.raw_start_eq
  have he := v.raw_end_eq
  have hPos := v.site_location_eq alt
  constructor
  · by_cases h₁ : v.paddedLeft=0
    · refine ⟨_,hm v hv,?_⟩
      rw [hPos.1]
      omega
    · have hloc : v.lo∈v.fringePositions := by
        unfold fringePositions
        apply List.mem_append_left
        exact List.mem_range'_1.mpr ⟨le_rfl,by omega⟩
      obtain ⟨z,hz,hz',_,_⟩ := hfr v hv _ hloc
      exact ⟨z,hz,hz'⟩
  · by_cases h₂ : v.paddedRight=0
    · refine ⟨_,hm v hv,?_⟩
      rw [hPos.1,hPos.2,← endRaw]
      omega
    · have hloc : v.hi-1∈v.fringePositions := by
        unfold fringePositions
        apply List.mem_append_right
        exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
      obtain ⟨z,hz,hz',hw,_⟩ := hfr v hv _ hloc
      have hn : 0 < v.hi := by omega
      exact ⟨z,hz,by omega⟩

end P11.FixedTyping.LocalPeriod.FramedSite

namespace P11.FixedTyping.LocalPeriod

open BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A}

/-- Read an intervening gap directly in the original literal yield.
This connects the stored replay gap to the physical substring,
including when the two bounding markers are protected leaves. -/
theorem layout_gap_slice (w : Layout G) (earlier later : List (Layout.Frame G))
    (gap : List (Slot G)) (next : Slot G) (h : w.middle=earlier++(gap,next)::later) :
    slice (w.seedWord (fun _ => false) 0)
      ((Layout.oldGap w.front).length+(w.first.word false).length+Layout.bodyWidth earlier)
      (Layout.oldGap gap).length = Layout.oldGap gap := by
  let pre := Layout.oldGap w.front ++ w.first.word false ++ Layout.seedBody (fun _ => false) earlier 1
  let post := next.word false ++ Layout.seedBody (fun _ => false) later (1+earlier.length+1) ++
    Layout.oldGap w.back
  have hp : (w.seedWord (fun _ => false) 0) = pre ++ (Layout.oldGap gap ++ post) := by
    simp only [Layout.seedWord, h,Layout.seedBody_append,Layout.seedBody,Nat.zero_add,pre,post,List.append_assoc]
  have hl : pre.length =
      (Layout.oldGap w.front).length+(w.first.word false).length+Layout.bodyWidth earlier := by
    simp only [pre,List.length_append,Layout.bodyWidth_length,Nat.add_assoc]
  rw [hp,← hl,slice,List.drop_left,List.take_left]

end P11.FixedTyping.LocalPeriod
