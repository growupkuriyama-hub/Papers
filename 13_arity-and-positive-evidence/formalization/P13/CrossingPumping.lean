import P13.CrossingExample

/-! The combinatorial part of the CFL pumping proof for the
crossing example. Even the weaker deletion-only conclusion of
the pumping lemma fails, with the window bound measured in
actual list positions. -/
namespace P13.Examples.Crossing
open P11.FixedTyping

private theorem letter_ranges (r i : ℕ) (hi : i<(word r r).length) :
    ((word r r)[i]=0 → i<r) ∧ ((word r r)[i]=1 → i<2*r) ∧
    ((word r r)[i]=3 → 2*r+1 ≤ i) ∧ ((word r r)[i]=4 → 3*r+1 ≤ i) := by
  simp only [word,List.append_assoc,List.getElem_append,List.length_replicate,List.length_singleton,List.getElem_replicate,
    List.getElem_singleton]
  split
  · simp_all
  · split
    · simp_all
      omega
    · split
      · simp
      · split
        · simp_all
          omega
        · simp_all
          omega

private theorem inside_window {r : ℕ} {u block z : List Letter}
    (hw : word r r=u++block++z) {a : Letter} (ha : a∈block) :
    ∃ i, ∃ (hi : i<(word r r).length),
      (word r r)[i]=a ∧ u.length ≤ i ∧ i<u.length+block.length := by
  obtain ⟨j,hj,hAt⟩ := List.getElem_of_mem ha
  let i := u.length+j
  have hLen : i<(word r r).length := by rw [hw]; simp only [List.length_append,i]; omega
  refine ⟨i,hLen,?_,by dsimp [i]; omega,by dsimp [i]; omega⟩
  have ht : i<(u++block).length := by simp only [List.length_append,i]; omega
  calc
    (word r r)[i]=(u++block++z)[i]'(hw ▸ hLen) := by simp only [hw]
    _=(u++block)[i] := List.getElem_append_left ht
    _=block[j] := by
      rw [List.getElem_append_right (show u.length ≤ i by dsimp [i]; omega)]
      simp [i]
    _=a := hAt

theorem short_window_cannot_reach_matched_blocks {r : ℕ} {u block z : List Letter}
    (hw : word r r=u++block++z) (hLength : block.length≤r) :
    ¬(0∈block ∧ 3∈block) ∧ ¬(1∈block ∧ 4∈block) := by
  constructor
  · rintro ⟨hFirst,hSecond⟩
    obtain ⟨i,hi,hAt,hi0,hi1⟩ := inside_window hw hFirst
    obtain ⟨j,hj,hBt,hj0,hj1⟩ := inside_window hw hSecond
    have hI := (letter_ranges r i hi).1 hAt
    have hJ := (letter_ranges r j hj).2.2.1 hBt
    omega
  · rintro ⟨hFirst,hSecond⟩
    obtain ⟨i,hi,hAt,hi0,hi1⟩ := inside_window hw hFirst
    obtain ⟨j,hj,hBt,hj0,hj1⟩ := inside_window hw hSecond
    have hI := (letter_ranges r i hi).2.1 hAt
    have hJ := (letter_ranges r j hj).2.2.2 hBt
    omega

/-- The deletion-only part of the CFL pumping property. Every
ordinary pumping decomposition has this property by pumping zero. -/
def PumpingDown (L : List Letter→Prop) : Prop :=
  ∃ r>0, ∀ w : List Letter, L w → r≤w.length →
    ∃ u v x y z : List Letter,
      w=u++(v++x++y)++z ∧ (v++x++y).length≤r ∧ v++y≠[] ∧ L (u++x++z)

theorem crossing_not_pumping_down : ¬PumpingDown wellFormed := by
  rintro ⟨r,hr,hPump⟩
  let w := word r r
  have hwL : wellFormed w := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := word_counts r r
    exact ⟨word_sorted r r,by rwa [h0],by rwa [h1],h2,h0.trans h3.symm,h1.trans h4.symm⟩
  have hLong : r≤w.length := by simp [w,word]
  obtain ⟨u,v,x,y,z,hCut,hShort,hNon,hKeep⟩ := hPump w hwL hLong
  have hUntouch := short_window_cannot_reach_matched_blocks hCut hShort
  have conservation (c : Letter) : w.count c=(u++x++z).count c+(v++y).count c := by
    conv_lhs => rw [hCut]
    simp only [List.count_append]
    omega
  obtain ⟨_,_,_,hSep,hBal0,hBal1⟩ := hwL
  obtain ⟨_,_,_,hSep',hBal0',hBal1'⟩ := hKeep
  have hNoSep : (v++y).count 2=0 := by have := conservation 2; omega
  have hDel0 : (v++y).count 0=(v++y).count 3 := by
    have := conservation 0
    have := conservation 3
    omega
  have hDel1 : (v++y).count 1=(v++y).count 4 := by
    have := conservation 1
    have := conservation 4
    omega
  have incl {c : Letter} (hc : c∈v++y) : c∈v++x++y := by
    rcases List.mem_append.mp hc with hv|hy
    · exact List.mem_append_left _ (List.mem_append_left _ hv)
    · exact List.mem_append_right _ hy
  have no03 (hc : 0∈v++y ∨ 3∈v++y) : False := by
    have hp : 0<(v++y).count 0 := by
      rcases hc with h|h
      · exact List.count_pos_iff.mpr h
      · rw [hDel0]; exact List.count_pos_iff.mpr h
    exact hUntouch.1 ⟨incl (List.count_pos_iff.mp hp),incl (List.count_pos_iff.mp (hDel0 ▸ hp))⟩
  have no14 (hc : 1∈v++y ∨ 4∈v++y) : False := by
    have hp : 0<(v++y).count 1 := by
      rcases hc with h|h
      · exact List.count_pos_iff.mpr h
      · rw [hDel1]; exact List.count_pos_iff.mpr h
    exact hUntouch.2 ⟨incl (List.count_pos_iff.mp hp),incl (List.count_pos_iff.mp (hDel1 ▸ hp))⟩
  obtain ⟨a,l,hHead⟩ := List.exists_cons_of_ne_nil hNon
  have hA : a∈v++y := by simp [hHead]
  fin_cases a
  · exact no03 (.inl hA)
  · exact no14 (.inl hA)
  · exact (List.count_eq_zero.mp hNoSep) hA
  · exact no03 (.inr hA)
  · exact no14 (.inr hA)

end P13.Examples.Crossing
