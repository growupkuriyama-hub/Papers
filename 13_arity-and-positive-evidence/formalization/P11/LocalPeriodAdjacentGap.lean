import P11.LocalPeriodFringePlan

/-! Ordered locations with an empty intervening span are adjacent
in the stored parse plan. The comparison is on source coordinates. -/

namespace P11.FixedTyping.BinaryCFG.Mark

variable {N A : Type*} {G : BinaryCFG N A}

/-- If no selected slot is wholly between x and y, their occurrence
indices are consecutive. Neither slot itself need be a full site. -/
theorem locations_adjacent {xs : List (Located G)} {x y : Located G}
    (hp : xs.Pairwise (fun a b => a.1+a.width≤b.1))
    (hx : x∈xs) (hy : y∈xs) (hxy : x.1+x.width≤y.1)
    (hbetween : ∀ z∈xs, ¬(x.1+x.width≤z.1 ∧ z.1+z.width≤y.1)) :
    ∃ pre post, xs=pre++[x,y]++post := by
  have hxpos := x.width_pos
  have hypos := y.width_pos
  obtain ⟨pre,tail,he⟩ := List.append_of_mem hx
  have hp' := he ▸ hp
  have hy' : y∈tail := by
    rw [he] at hy
    rcases List.mem_append.mp hy with hy | hy
    · have hh := (List.pairwise_append.mp hp').2.2 y hy x List.mem_cons_self
      omega
    · rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact hy
  obtain ⟨mid,post,hm⟩ := List.append_of_mem hy'
  have hm0 : mid=[] := by
    by_contra hn
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil mid hn
    have hallz : z∈xs := by
      rw [he,hm]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
    have hleft := (List.pairwise_cons.mp (List.pairwise_append.mp hp').2.1).1 z
      (by rw [hm]; exact List.mem_append_left _ hz)
    have hpTail := (List.pairwise_cons.mp (List.pairwise_append.mp hp').2.1).2
    rw [hm] at hpTail
    have hright := (List.pairwise_append.mp hpTail).2.2 z hz y List.mem_cons_self
    exact hbetween z hallz ⟨hleft,hright⟩
  exact ⟨pre,post,by simp [he,hm,hm0,List.append_assoc]⟩

end P11.FixedTyping.BinaryCFG.Mark

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

private theorem frame_width_nonneg (v : FramedSite p Y a copies base) : v.lo≤v.hi := by
  have hl := v.raw_start_eq
  have hr := v.raw_end_eq
  unfold endRaw at hr
  omega

/-- Right/left boundary slots of consecutive framed sites really are
adjacent in the sorted replay layout. A selected slot between them
would have to lie in a site before or after that empty gap. -/
theorem consecutive_site_markers {m : Mark G p}
    {pre post : List (FramedSite p Y a copies base)} {v w : FramedSite p Y a copies base}
    (hdis : (pre++v::w::post).Pairwise (fun i j => i.hi≤j.lo))
    (hcover : ∀ z ∈ m.locations 0, ∃ i ∈ pre++v::w::post, i.lo≤z.1 ∧ z.1+z.width ≤ i.hi)
    {x y : Located G} (hx : x∈m.locations 0) (hy : y∈m.locations 0)
    (hxEnd : x.1+x.width=v.hi) (hyStart : y.1=w.lo) :
    ∃ before after, m.locations 0=before++[x,y]++after := by
  have hpre := (List.pairwise_append.mp hdis).2.2
  have htail := (List.pairwise_append.mp hdis).2.1
  have hvw := (List.pairwise_cons.mp htail).1 w (List.mem_cons_self)
  have hpost := (List.pairwise_cons.mp htail.tail).1
  apply Mark.locations_adjacent (m.location_disjoint 0) hx hy
  · rwa [hxEnd,hyStart]
  · intro z hz ⟨hl,hr⟩
    rw [hxEnd] at hl
    rw [hyStart] at hr
    obtain ⟨i,hi,hlo,hhi⟩ := hcover z hz
    have hpos := z.width_pos
    rcases List.mem_append.mp hi with hp | hi
    · have hle := hpre i hp v List.mem_cons_self
      have hv0 := v.frame_width_nonneg
      omega
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have hle := hpost i hi
          have hw0 := w.frame_width_nonneg
          omega

end P11.FixedTyping.LocalPeriod.FramedSite

namespace P11.FixedTyping.BinaryCFG.Layout

variable {N A : Type*} {G : BinaryCFG N A}

private theorem neighbor_gap {frames : List (Frame G)} {previous x y : Located G}
    {pre post : List (Located G)}
    (h : previous :: bodyPositions frames (previous.1+previous.width) = pre++[x,y]++post) :
    ∃ earlier later gap, frames=earlier++(gap,y.2)::later ∧
      y.1=x.1+x.width+(oldGap gap).length ∧
      x.1+x.width=previous.1+previous.width+bodyWidth earlier := by
  induction frames generalizing previous pre post with
  | nil =>
    have hh := congrArg List.length h
    simp only [bodyPositions,List.length_cons,List.length_nil,List.length_append] at hh
    omega
  | cons g gs ih =>
    let next : Located G := (previous.1+previous.width+(oldGap g.1).length,g.2)
    change previous :: next :: bodyPositions gs (next.1+next.width)=pre++[x,y]++post at h
    cases pre with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      have h₁ := h.1
      have h₂ := h.2.1
      subst x y
      exact ⟨[],gs,g.1,by cases g; rfl,rfl,rfl⟩
    | cons p ps =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨earlier,later,gap,hframe,hcoord,hpreWidth⟩ := ih h.2
      refine ⟨g::earlier,later,gap,by simp only [List.cons_append,hframe],hcoord,?_⟩
      simpa only [next,bodyWidth,Located.width,SlotWidth,Nat.add_assoc] using hpreWidth

/-- Recover the exact intervening gap and its original width from
any adjacent pair of the plan's actual marked coordinates. -/
theorem gap_between_neighbors (w : Layout G) {base : ℕ} {x y : Located G}
    {pre post : List (Located G)}
    (h : w.locations base=pre++[x,y]++post) :
    ∃ earlier later gap, w.middle=earlier++(gap,y.2)::later ∧
      y.1=x.1+x.width+(oldGap gap).length ∧
      x.1+x.width=base+(oldGap w.front).length+(w.first.word false).length+bodyWidth earlier := by
  let first : Located G := (base+(oldGap w.front).length,w.first)
  change first::bodyPositions w.middle (first.1+first.width)=pre++[x,y]++post at h
  exact neighbor_gap h

end P11.FixedTyping.BinaryCFG.Layout

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

/-- Package the gap between two adjacent aligned sites as a real
replay slot-list, with exact old spelling and bounded new spelling. -/
theorem actual_gap_between_sites {T : ℕ} (short : ShortChoice G T) {m : Mark G p}
    {pre post : List (FramedSite p Y a copies base)} {v w : FramedSite p Y a copies base}
    (hdis : (pre++v::w::post).Pairwise (fun i j => i.hi≤j.lo))
    (hcover : ∀ z ∈ m.locations 0, ∃ i ∈ pre++v::w::post, i.lo≤z.1 ∧ z.1+z.width ≤ i.hi)
    {x y : Located G} (hx : x∈m.locations 0) (hy : y∈m.locations 0)
    (hxEnd : x.1+x.width=v.hi) (hyStart : y.1=w.lo) :
    ∃ earlier later gap,
      (m.compile short).layout.middle=earlier++(gap,y.2)::later ∧
      Layout.oldGap gap=slice p.yield v.hi (w.lo-v.hi) ∧
      (Layout.gapWord gap true).length≤2*p.height*T := by
  obtain ⟨before,after,he⟩ := consecutive_site_markers hdis hcover hx hy hxEnd hyStart
  let lay := (m.compile short).layout
  have hloc : lay.locations 0=before++[x,y]++after := (m.compile_locations short 0).trans he
  obtain ⟨earlier,later,gap,hgap,hcoord,hpreWidth⟩ := lay.gap_between_neighbors hloc
  have hOld : lay.seedWord (fun _ => false) 0=p.yield := by
    dsimp only [lay]
    rw [← Plan.replaySeeds_yield,Plan.replaySeeds_all_old,m.compile_original]
  have hslice := layout_gap_slice lay earlier later gap y.2 hgap
  rw [hOld] at hslice
  simp only [Nat.zero_add] at hpreWidth
  rw [← hpreWidth,hxEnd] at hslice
  have hlen : (Layout.oldGap gap).length=w.lo-v.hi := by
    rw [hyStart,hxEnd] at hcoord
    omega
  rw [hlen] at hslice
  refine ⟨earlier,later,gap,hgap,hslice.symm,(m.gap_short_bound short (g:=(gap,y.2)) ?_)⟩
  rw [hgap]
  exact List.mem_append_right _ List.mem_cons_self

end P11.FixedTyping.LocalPeriod.FramedSite
