import P11.CFGDepthFrontier

/-! Ordinary thickness of the positive aligned-block product, with an
explicit polynomial bound for fixed width. Both the fringe count and
the unprotected-occurrence contraction use actual parse positions. -/

namespace P11.FixedTyping.BinaryCFG

open AlignedBlocks
variable {N A : Type*} {G : BinaryCFG N A} {X : N}

private theorem last_body_position (xs : List (Layout.Frame G)) (off : ℕ) (h : xs≠[]) :
    ∃ z ∈ Layout.bodyPositions xs off, z.1+z.width=off+Layout.bodyWidth xs := by
  induction xs generalizing off with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases hn : xs=[]
    · subst xs
      exact ⟨_,List.mem_cons_self,by simp [Layout.bodyWidth,Located.width,Layout.SlotWidth,Nat.add_assoc]⟩
    · obtain ⟨z,hz,he⟩ := ih (off+(Layout.oldGap x.1).length+Layout.SlotWidth x.2) hn
      exact ⟨z,List.mem_cons_of_mem _ hz,by simpa [Layout.bodyWidth,Nat.add_assoc] using he⟩

private theorem layout_fringe_lengths (w : Layout G) {H K : ℕ}
    (h : ∀ z ∈ w.locations 0, H ≤ z.1 ∧ z.1+z.width+K ≤ (w.seedWord (fun _ => false) 0).length) :
    H ≤ (Layout.oldGap w.front).length ∧ K ≤ (Layout.oldGap w.back).length := by
  have hf := h _ (List.mem_cons_self : (_,w.first) ∈ w.locations 0)
  refine ⟨by simpa only [Nat.zero_add] using hf.1,?_⟩
  have hlen : (w.seedWord (fun _ => false) 0).length =
      (Layout.oldGap w.front).length+Layout.SlotWidth w.first+Layout.bodyWidth w.middle+
        (Layout.oldGap w.back).length := by
    simp only [Layout.seedWord,List.length_append,Layout.word_false_length,Layout.bodyWidth_length]
  by_cases hm : w.middle=[]
  · rw [hlen,hm] at hf
    simp only [Layout.bodyWidth,Nat.add_zero,Nat.zero_add,Located.width,Layout.SlotWidth] at hf
    omega
  · obtain ⟨z,hz,he⟩ := last_body_position w.middle
      (0+(Layout.oldGap w.front).length+Layout.SlotWidth w.first) hm
    have ht := (h z (List.mem_cons_of_mem _ hz)).2
    rw [he,hlen] at ht
    omega

private theorem move_fringes {H K front back p q : List A}
    (ho : HasEnds H K p) (hp : HasEnds front back p) (hq : HasEnds front back q)
    (hH : H.length ≤ front.length) (hK : K.length ≤ back.length) :
    HasEnds H K q := by
  obtain ⟨x,hx⟩ := ho
  obtain ⟨y,hy⟩ := hp
  obtain ⟨z,hz⟩ := hq
  have hl : H <+: front := by
    have h₁ : H <+: p := ⟨x++K,by simpa [List.append_assoc] using hx.symm⟩
    have h₂ : front <+: p := ⟨y++back,by simpa [List.append_assoc] using hy.symm⟩
    rcases List.prefix_or_prefix_of_prefix h₁ h₂ with h | h
    · exact h
    · rw [h.eq_of_length_le hH]
  have hr : K <:+ back := by
    have h₁ : K <:+ p := ⟨H++x,hx.symm⟩
    have h₂ : back <:+ p := ⟨front++y,hy.symm⟩
    rcases List.suffix_or_suffix_of_suffix h₁ h₂ with h | h
    · exact h
    · rw [h.eq_of_length_le hK]
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨l++z++r,by rw [hz,← hl,← hr]; simp only [List.append_assoc]⟩

private theorem fringe_count (xs : List (Located G)) {H K n : ℕ}
    (hP : xs.Pairwise (fun z w => z.1+z.width ≤ w.1))
    (hbound : ∀ z ∈ xs, z.1+z.width ≤ n)
    (hout : ∀ z ∈ xs, ¬(H ≤ z.1 ∧ z.1+z.width+K ≤ n)) :
    xs.length ≤ H+K := by
  let cut (z : Located G) := if z.1 < H then z.1 else z.1+z.width-1
  have hpoint (z : Located G) : z.1 ≤ cut z ∧ cut z < z.1+z.width := by
    have hz := z.width_pos
    dsimp [cut]
    split <;> omega
  have hstrict : (xs.map cut).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hP.imp (fun {z w} h => (hpoint z).2.trans_le (h.trans (hpoint w).1))
  have hnodup : (xs.map cut).Nodup := hstrict.imp (fun h => ne_of_lt h)
  have hs : (xs.map cut).toFinset ⊆ Finset.range H ∪ Finset.Ico (n-K) n := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have ho := hout z hz
    have hb := hbound z hz
    have hz' := z.width_pos
    apply Finset.mem_union.mpr
    by_cases h : z.1 < H
    · exact Or.inl (Finset.mem_range.mpr (by simpa only [cut,if_pos h]))
    · apply Or.inr
      rw [Finset.mem_Ico]
      simp only [cut,if_neg h]
      omega
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup hnodup,List.length_map,Finset.card_range,Nat.card_Ico] at hc
  omega

private theorem filter_partition {I : Type*} (xs : List I) (f : I → Bool) :
    (xs.filter f).length+(xs.filter fun x => !(f x)).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h] <;> omega

/-- No depth of a shortest framed parse has D unprotected long
occurrences. At most one additional long occurrence can be charged
to each protected letter at that depth. -/
theorem Parse.framed_depth_bound {D T : ℕ} (p : Parse G X) (short : ShortChoice G T)
    {H K : List A} (hD : 0 < D) (hp : HasEnds H K p.yield)
    (minlen : ∀ q : Parse G X, HasEnds H K q.yield →
      q.yield.length ≡ p.yield.length [MOD D] → p.yield.length ≤ q.yield.length) (k : ℕ) :
    ((p.depthSpans short k 0).filter fun z => decide (T < z.width)).length  ≤ 
      H.length+K.length+(D-1) := by
  classical
  let n := p.yield.length
  let layer := p.depthSpans short k 0
  let long := layer.filter fun z => decide (T < z.width)
  let interior (i l : ℕ) := decide (H.length ≤ i ∧ i+l+K.length ≤ n)
  let inside := long.filter fun z => interior z.1 z.width
  let outside := long.filter fun z => !(interior z.1 z.width)
  let keep (i l : ℕ) := decide (T < l ∧ H.length ≤ i ∧ i+l+K.length ≤ n)
  have hinside : inside = layer.filter (fun z => keep z.1 z.width) := by
    simp only [inside,long,List.filter_filter]
    congr 1
    funext z
    by_cases hz : T < z.width <;> by_cases hh : H.length≤z.1 <;>
      by_cases hk : z.1+z.width+K.length≤n <;> simp [interior,keep,hz,hh,hk]
  have hgeo := p.depthSpans_geometry short k 0
  have hout : outside.length ≤ H.length+K.length := fringe_count _
    ((hgeo.1.filter _).filter _) (by intro z hz; have hh := (hgeo.2 z
      (List.mem_of_mem_filter (List.mem_of_mem_filter hz))).2; simpa using hh) (by
      intro z hz
      have hh := (List.mem_filter.mp hz).2
      simp only [Bool.not_eq_true',interior,decide_eq_false_iff_not] at hh
      exact hh)
  have hI : inside.length < D := by
    by_contra hn
    have hbig : D ≤ inside.length := Nat.le_of_not_gt hn
    have hl := p.markDepth_locations short keep k 0
    rw [← hinside] at hl
    cases hm : p.markDepth short keep k 0 with
    | none =>
      rw [hm] at hl
      change []=inside at hl
      rw [← hl] at hbig
      simp at hbig
      omega
    | some m =>
      rw [hm] at hl
      change m.locations 0 = inside at hl
      have hmem (z) (hz : z ∈ m.locations 0) :
          z ∈ layer ∧ T < z.width ∧ H.length ≤ z.1 ∧ z.1+z.width+K.length ≤ n := by
        rw [hl,hinside] at hz
        simpa only [List.mem_filter,keep,decide_eq_true_eq] using hz
      have hshort (s) (hs : s ∈ m.selected) : s.2.after.yield.length < s.2.before.yield.length := by
        rw [← m.locations_selected 0] at hs
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
        exact (p.depthSpans_short short k 0 z (hmem z hz).1).trans_lt (hmem z hz).2.1
      let W := (m.compile short).layout
      have hword : p.yield=W.seedWord (fun _ => false) 0 := by
        rw [← Plan.replaySeeds_yield,Plan.replaySeeds_all_old,m.compile_original]
      have hF := layout_fringe_lengths W (H:=H.length) (K:=K.length) (fun z hz => by
        have hz' : z ∈ m.locations 0 := (m.compile_locations short 0) ▸ hz
        exact ⟨(hmem z hz').2.2.1,by rw [← hword]; exact (hmem z hz').2.2.2⟩)
      obtain ⟨q,hq,hmod,hends⟩ := m.shorter_same_residue short hD
        (by rwa [← m.locations_length 0,hl]) hshort
      have hold : HasEnds (Layout.oldGap W.front) (Layout.oldGap W.back) p.yield :=
        hword.symm ▸ W.seedWord_literal_ends _ _
      exact (Nat.not_le_of_lt hq) (minlen q (move_fringes hp hold hends hF.1 hF.2) hmod)
  have he := filter_partition long (fun z => interior z.1 z.width)
  change inside.length+outside.length=long.length at he
  change long.length ≤ _
  omega

end P11.FixedTyping.BinaryCFG

namespace P11.FixedTyping.AlignedBlocks

open LetterTransducer BinaryCFG
variable {N A : Type*}

def sliceBound (D E N T : ℕ) : ℕ :=
  max (4*E) ((1+2*(5*E)*N*((4*E+4)*D)^2)*T)

/-- Ordinary thickness of the actual positive block-slice grammar.
No type or shortest typed-yield bound appears among the hypotheses. -/
theorem slice_hasShort [Fintype N] [Finite A] (G : BinaryCFG N A)
    {D E T : ℕ} {pre tail : List A} (hD : 0 < D) (hDE : D ≤ E) (hp : pre.length < E) (ht : tail.length < E)
    (hT : 1 ≤ T) (short : ShortChoice G T) :
    HasShort (sliceGrammar G D pre tail) (sliceBound D E (Fintype.card N) T) := by
  apply Product.hasShort_of_cell_input_bound
  rintro ⟨X,s,t⟩ ⟨out,hn,p,hr⟩
  by_cases hs : p.yield.length ≤ 4*E
  · exact ⟨p,out,hn,hr,hs.trans (Nat.le_max_left ..)⟩
  · obtain ⟨H,K,hHK,hends,hreach⟩ := frame_long_cell hD hDE hp ht (Nat.lt_of_not_ge hs) ⟨out,hn,hr⟩
    obtain ⟨q,hq,hmod,hH,hmin⟩ := shortest_with_ends hD H K p hends
    obtain ⟨out',hne,hr'⟩ := hreach q.yield hq hmod
    have hW : ∀ k, ((q.depthSpans short k 0).filter fun z => decide (T < z.width)).length  ≤  5*E := by
      intro k
      have hl := q.framed_depth_bound short hD hq
        (fun r hr hm => hmin r hr (hm.trans hmod)) k
      omega
    have hbound := q.length_of_depth_width short hT 0 hW
    have hh : q.height ≤ Fintype.card N*((4*E+4)*D)^2 := by
      have he : H.length+K.length+3=4*E+4 := by omega
      rwa [he] at hH
    refine ⟨q,out',hne,hr',hbound.trans (?_ : _ ≤ sliceBound D E (Fintype.card N) T)⟩
    apply le_trans _ (Nat.le_max_right ..)
    rw [Nat.mul_assoc (2*(5*E)) (Fintype.card N)]
    exact Nat.mul_le_mul_right T (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) 1)

end P11.FixedTyping.AlignedBlocks
