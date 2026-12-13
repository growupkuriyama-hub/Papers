import P11.LocalPeriodNativeCodes
import P11.LocalPeriodSignedSums
import P11.SentinelSpacing

/-! Integer positions used for greedy code selection are not an
annotation of the derivation: they are the true scaled start
coordinates. Filtering them selects an ordered subset of actual
sites and loses neither count nor distinctness. -/

namespace P11.FixedTyping.LocalPeriod.FramedSite

open BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {copies base : ℕ}

abbrev Sites := List (FramedSite p Y a copies base)

def startCopy (v : FramedSite p Y a copies base) : ℕ := (v.lo-base)/a.length

def endCopy (v : FramedSite p Y a copies base) : ℕ := (v.hi-base)/a.length

theorem lo_eq_mul (v : FramedSite p Y a copies base) (ha : 0<a.length) :
    v.lo=base+v.startCopy*a.length := by
  have h := Nat.div_mul_cancel (v.aligned_cuts ha).1
  have hb : base≤v.lo := Nat.le_add_right _ _
  unfold startCopy
  omega

theorem hi_eq_mul (v : FramedSite p Y a copies base) (ha : 0<a.length) :
    v.hi=base+v.endCopy*a.length := by
  have h := Nat.div_mul_cancel (v.aligned_cuts ha).2
  have hb : base≤v.lo := Nat.le_add_right _ _
  have he := v.aligned_le
  unfold endCopy
  omega

theorem lo_lt_hi (v : FramedSite p Y a copies base) : v.lo<v.hi := by
  have hs := v.raw_start_eq
  have he := v.raw_end_eq
  have hp : 0<v.site.before.yield.length := List.length_pos_iff.mpr v.site.before.yield_ne_nil
  unfold endRaw at he
  omega

theorem start_lt_end (v : FramedSite p Y a copies base) (ha : 0<a.length) :
    v.startCopy<v.endCopy := by
  apply Nat.lt_of_mul_lt_mul_right (a := a.length)
  have h := v.lo_lt_hi
  rw [v.lo_eq_mul ha,v.hi_eq_mul ha] at h
  omega

theorem end_le_total (v : FramedSite p Y a copies base) (ha : 0<a.length) :
    v.endCopy≤copies := by
  apply Nat.le_of_mul_le_mul_right _ ha
  have h := v.insideRight
  change v.offset+v.width+v.paddedRight≤(powerWord a copies).length at h
  have h' : v.hi≤base+copies*a.length := by
    rw [powerWord_length] at h
    unfold hi
    omega
  rw [v.hi_eq_mul ha] at h'
  omega

theorem start_lt_of_disjoint (v w : FramedSite p Y a copies base) (ha : 0<a.length)
    (h : v.hi≤w.lo) : v.startCopy<w.startCopy := by
  apply Nat.lt_of_mul_lt_mul_right (a := a.length)
  have h₀ := v.lo_lt_hi.trans_le h
  rw [v.lo_eq_mul ha,w.lo_eq_mul ha] at h₀
  omega

theorem distance_eq (v w : FramedSite p Y a copies base) (ha : 0<a.length) :
    (w.lo-v.lo)/a.length=w.startCopy-v.startCopy := by
  rw [w.lo_eq_mul ha,v.lo_eq_mul ha,Nat.add_sub_add_left,←Nat.sub_mul,Nat.mul_div_cancel _ ha]

theorem gap_copies_eq (v w : FramedSite p Y a copies base) (ha : 0<a.length) :
    (w.lo-v.hi)/a.length=w.startCopy-v.endCopy := by
  rw [w.lo_eq_mul ha,v.hi_eq_mul ha,Nat.add_sub_add_left,←Nat.sub_mul,Nat.mul_div_cancel _ ha]

def points (xs : Sites (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base)) : Finset ℤ :=
  (xs.map (fun x => (x.startCopy : ℤ))).toFinset

theorem points_card (xs : Sites (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base))
    (ha : 0<a.length) (hd : xs.Pairwise (fun v w => v.hi≤w.lo)) :
    (points xs).card=xs.length := by
  have h : (xs.map (fun x => (x.startCopy : ℤ))).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hd.imp (fun {v w} h => by exact_mod_cast v.start_lt_of_disjoint w ha h)
  have hn : (xs.map (fun x => (x.startCopy : ℤ))).Nodup := h.imp (fun r => ne_of_lt r)
  simp only [points,List.toFinset_card_of_nodup hn,List.length_map]

theorem filter_points (xs : Sites (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base))
    (pts : Finset ℤ) (hpts : pts⊆points xs) :
    points (xs.filter (fun x => decide ((x.startCopy : ℤ)∈pts)))=pts := by
  ext c
  constructor
  · intro hc
    simp only [points,List.mem_toFinset,List.mem_map] at hc
    obtain ⟨x,hx,rfl⟩ := hc
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro hc
    have hs := hpts hc
    simp only [points,List.mem_toFinset,List.mem_map] at hs ⊢
    obtain ⟨x,hx,rfl⟩ := hs
    exact ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true hc⟩,rfl⟩

theorem selected_sites (xs : Sites (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base))
    (ha : 0<a.length) (hd : xs.Pairwise (fun v w => v.hi≤w.lo))
    (chosen : List ℤ) (hn : chosen.Nodup) (hc : ∀ c∈chosen, c∈points xs) :
    ∃ ys : Sites (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base),
      ys.length=chosen.length ∧ ys.Pairwise (fun v w => v.hi≤w.lo) ∧
      ∀ v∈ys, v∈xs ∧ (v.startCopy : ℤ)∈chosen := by
  let ys := xs.filter (fun x => decide ((x.startCopy : ℤ)∈chosen.toFinset))
  have hy := hd.filter (fun x => decide ((x.startCopy : ℤ)∈chosen.toFinset))
  have hSub : chosen.toFinset⊆points xs := fun c hc' => hc c (List.mem_toFinset.mp hc')
  refine ⟨ys,?_,hy,?_⟩
  · rw [← points_card ys ha hy,filter_points _ _ hSub,List.toFinset_card_of_nodup hn]
  · intro v hv
    obtain ⟨hm,he⟩ := List.mem_filter.mp hv
    exact ⟨hm,List.mem_toFinset.mp (of_decide_eq_true he)⟩

theorem least_sites {U : ℕ} (xs : Sites (p:=p) (Y:=Y) (a:=a) (copies:=copies) (base:=base))
    (ha : 0<a.length) (hd : xs.Pairwise (fun v w => v.hi≤w.lo))
    (hm : 2≤xs.length) (hU : ∀ v∈xs, v.endCopy≤U) :
    ∃ (v w : FramedSite p Y a copies base) (D : ℕ), (v,w)∈orderedPairs xs ∧
      v.hi≤w.lo ∧ D=w.startCopy-v.startCopy ∧ 0<D ∧
      (xs.length-1)*D<U ∧
      ∀ u t, (u,t)∈orderedPairs xs → D≤t.startCopy-u.startCopy := by
  let zs := xs.map FramedSite.startCopy
  have hZ : zs.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hd.imp (fun {v w} h => v.start_lt_of_disjoint w ha h)
  have hh : 2≤zs.length := by simpa only [zs,List.length_map] using hm
  obtain ⟨D,hD,h₀,hMin⟩ := exists_minimum_distance hZ hh
  have hc : ∀ z∈zs, z<U := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact (v.start_lt_end ha).trans_le (hU v hv)
  have hn : 0<U := by
    cases h : zs with
    | nil => simp [h] at hh
    | cons x xs => exact Nat.zero_lt_of_lt (hc x (by simp [h]))
  have hSpan := diameter_lower hn hZ hc hMin
  obtain ⟨⟨i,j⟩,hmD,rfl⟩ := List.mem_map.mp hD
  change (i,j)∈orderedPairs (xs.map FramedSite.startCopy) at hmD
  rw [orderedPairs_map] at hmD
  obtain ⟨⟨v,w⟩,hPair,hEq⟩ := List.mem_map.mp hmD
  cases hEq
  refine ⟨v,w,w.startCopy-v.startCopy,hPair,orderedPairs_rel hd hPair,rfl,h₀,?_,?_⟩
  · simpa only [zs,List.length_map] using hSpan
  · intro u t hut
    apply hMin
    apply pair_gap_mem
    change (u.startCopy,t.startCopy)∈orderedPairs (xs.map FramedSite.startCopy)
    rw [orderedPairs_map]
    exact List.mem_map.mpr ⟨(u,t),hut,rfl⟩

end P11.FixedTyping.LocalPeriod.FramedSite
