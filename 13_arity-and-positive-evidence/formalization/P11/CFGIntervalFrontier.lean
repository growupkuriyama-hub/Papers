import P11.CFGSentinelPositions

/-! A replaceable frontier cut at arbitrary word coordinates. The
frontier follows only paths crossed by cuts. Subtrees not crossed by
a cut remain a single same-nonterminal replacement slot. -/

namespace P11.FixedTyping.BinaryCFG.CutFrontier

variable {N A : Type*} {G : BinaryCFG N A} {T : ℕ}

/-- Cuts at either endpoint need not generate any descent. -/
def interior (cuts : Finset ℕ) (base len : ℕ) : Finset ℕ :=
  cuts.filter (fun i => base < i ∧ i < base+len)

private def rootSlot (short : ShortChoice G T) {X : N}
    (p : Parse G X) (base : ℕ) : Located G :=
  (base,⟨X,⟨p,(short p).val⟩⟩)

def locations (short : ShortChoice G T) (cuts : Finset ℕ) :
    {X : N} → Parse G X → ℕ → List (Located G)
  | _, .leaf h, base => [rootSlot short (.leaf h) base]
  | _, .unit h p, base =>
    if (interior cuts base p.yield.length).Nonempty then locations short cuts p base
    else [rootSlot short (.unit h p) base]
  | _, .fork h p q, base =>
    if (interior cuts base (p.yield.length+q.yield.length)).Nonempty then
      locations short cuts p base ++ locations short cuts q (base+p.yield.length)
    else [rootSlot short (.fork h p q) base]

/-- A replay is a derivation, not a textual operation. Its selections
refer to the original coordinates, even when earlier slots are changed. -/
def replay (short : ShortChoice G T) (cuts : Finset ℕ) (change : ℕ → Bool) :
    {X : N} → Parse G X → ℕ → Parse G X
  | _, .leaf h, base =>
    if change base then (short (.leaf h)).val else .leaf h
  | _, .unit h p, base =>
    if (interior cuts base p.yield.length).Nonempty then .unit h (replay short cuts change p base)
    else if change base then (short (.unit h p)).val else .unit h p
  | _, .fork h p q, base =>
    if (interior cuts base (p.yield.length+q.yield.length)).Nonempty then
      .fork h (replay short cuts change p base) (replay short cuts change q (base+p.yield.length))
    else if change base then (short (.fork h p q)).val else .fork h p q

theorem replay_old (short : ShortChoice G T) (cuts : Finset ℕ)
    {X : N} (p : Parse G X) (base : ℕ) :
    replay short cuts (fun _ => false) p base = p := by
  induction p generalizing base <;> simp [replay, *]

theorem replay_yield (short : ShortChoice G T) (cuts : Finset ℕ) (change : ℕ → Bool)
    {X : N} (p : Parse G X) (base : ℕ) :
    (replay short cuts change p base).yield =
      (locations short cuts p base).flatMap (fun x => x.2.word (change x.1)) := by
  induction p generalizing base with
  | leaf h =>
    simp [replay,locations,rootSlot,Slot.word,Swap.choose]
  | unit h p ih =>
    simp only [replay,locations]
    split
    · exact ih base
    · simp only [rootSlot,List.flatMap_cons,List.flatMap_nil,List.append_nil,Slot.word,Swap.choose]
  | fork h p q ihp ihq =>
    simp only [replay,locations]
    split
    · simp only [Parse.yield,List.flatMap_append,ihp,ihq]
    · simp only [rootSlot,List.flatMap_cons,List.flatMap_nil,List.append_nil,Slot.word,Swap.choose]

theorem bounds (short : ShortChoice G T) (cuts : Finset ℕ)
    {X : N} (p : Parse G X) (base : ℕ) {x : Located G}
    (hx : x ∈ locations short cuts p base) :
    base ≤ x.1 ∧ x.1+x.width ≤ base+p.yield.length ∧
      ¬ (interior cuts x.1 x.width).Nonempty ∧ (x.2.word true).length ≤ T := by
  have single {Y : N} (r : Parse G Y) (base : ℕ)
      (hc : ¬ (interior cuts base r.yield.length).Nonempty) :
      let v := rootSlot short r base
      base ≤ v.1 ∧ v.1+v.width ≤ base+r.yield.length ∧
        ¬ (interior cuts v.1 v.width).Nonempty ∧ (v.2.word true).length ≤ T := by
    exact ⟨le_rfl,le_rfl,hc,(short r).property⟩
  induction p generalizing base with
  | leaf h =>
    simp only [locations,List.mem_singleton] at hx
    subst x
    exact single (.leaf h) base (by
      simp only [Parse.yield,List.length_cons,List.length_nil,interior,Finset.Nonempty,
        Finset.mem_filter]
      omega)
  | unit h p ih =>
    simp only [locations] at hx
    split at hx
    · exact ih base hx
    · obtain rfl := List.mem_singleton.mp hx
      exact single (.unit h p) base (by assumption)
  | fork h p q ihp ihq =>
    simp only [locations] at hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h₁,h₂,hn,ht⟩ := ihp base hx
        exact ⟨h₁,by simp only [Parse.yield,List.length_append]; omega,hn,ht⟩
      · obtain ⟨h₁,h₂,hn,ht⟩ := ihq (base+p.yield.length) hx
        exact ⟨by omega,by simp only [Parse.yield,List.length_append]; omega,hn,ht⟩
    · obtain rfl := List.mem_singleton.mp hx
      exact single (.fork h p q) base (by simpa only [Parse.yield,List.length_append] using ‹¬ _›)

private theorem interior_partition (cuts : Finset ℕ) (base m n : ℕ) :
    (interior cuts base m).card + (interior cuts (base+m) n).card ≤
      (interior cuts base (m+n)).card := by
  rw [← Finset.card_union_of_disjoint (show Disjoint (interior cuts base m)
      (interior cuts (base+m) n) from by
        rw [Finset.disjoint_left]
        simp only [interior,Finset.mem_filter]
        omega)]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · simp only [interior,Finset.mem_filter] at hx ⊢
    exact ⟨hx.1,by omega⟩
  · simp only [interior,Finset.mem_filter] at hx ⊢
    exact ⟨hx.1,by omega⟩

/-- At most one slot per original root, plus one per cut per level.
Multiple cuts may share a path. No distinct labels or minimum-length
properties are needed. -/
theorem count (short : ShortChoice G T) (cuts : Finset ℕ)
    {X : N} (p : Parse G X) (base : ℕ) :
    (locations short cuts p base).length ≤ (interior cuts base p.yield.length).card*p.height+1 := by
  induction p generalizing base with
  | leaf h => simp only [locations,List.length_cons,List.length_nil]; omega
  | unit h p ih =>
    simp only [locations,Parse.height,Parse.yield]
    split
    · exact (ih base).trans (by rw [Nat.mul_succ]; omega)
    · simp only [List.length_cons,List.length_nil]; omega
  | fork h p q ihp ihq =>
    simp only [locations,Parse.height,Parse.yield,List.length_append]
    split
    next hn =>
      rw [List.length_append]
      let u := (interior cuts base p.yield.length).card
      let v := (interior cuts (base+p.yield.length) q.yield.length).card
      let d := (interior cuts base (p.yield.length+q.yield.length)).card
      let hgt := max p.height q.height
      have hd : u+v ≤ d := interior_partition cuts base p.yield.length q.yield.length
      have hp : 1≤d := Finset.card_pos.mpr hn
      calc
        _ ≤ u*p.height+1+(v*q.height+1) := Nat.add_le_add (ihp _) (ihq _)
        _ ≤ u*hgt+1+(v*hgt+1) := Nat.add_le_add
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_left _ _)) _)
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right _ _)) _)
        _ = (u+v)*hgt+2 := by rw [Nat.add_mul]; omega
        _ ≤ d*hgt+2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
        _ ≤ d*(hgt+1)+1 := by rw [Nat.mul_succ]; omega
    · simp only [List.length_cons,List.length_nil]; omega


/-- A frontier slot lies wholly inside the selected half-open span. -/
def within {G : BinaryCFG N A} (l r : ℕ) (x : Located G) : Bool :=
  decide (l ≤ x.1 ∧ x.1+x.width ≤ r)

private theorem outside_has_no_selected (short : ShortChoice G T) (cuts : Finset ℕ)
    {X : N} (p : Parse G X) {base l r : ℕ}
    (h : base+p.yield.length≤l ∨ r≤base) :
    (locations short cuts p base).filter (within l r) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨ha,hb,-,-⟩ := bounds short cuts p base hx
  have hw := x.width_pos
  simp only [within,decide_eq_true_eq]
  rcases h with h | h <;> omega

/-- Extra cuts outside a target interval do not change the frontier
slots inside it. Thus any collection of disjoint intervals can be
edited on one shared frontier; their slots retain the individual
two-cut bound. -/
theorem filter_between (short : ShortChoice G T) (cuts : Finset ℕ)
    {l r : ℕ} (hlr : l ≤ r) (hl : l ∈ cuts) (hr : r ∈ cuts)
    (hc : ∀ c ∈ cuts, c ≤ l ∨ r ≤ c) {X : N}
    (p : Parse G X) (base : ℕ) :
    (locations short cuts p base).filter (within l r) =
      (locations short {l,r} p base).filter (within l r) := by
  have mono {b n : ℕ} :
      (interior {l,r} b n).Nonempty → (interior cuts b n).Nonempty := by
    rintro ⟨x,hx⟩
    simp only [interior,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hx
    refine ⟨x,Finset.mem_filter.mpr ⟨?_,hx.2⟩⟩
    rcases hx.1 with rfl | rfl <;> assumption
  have no_inside {b n : ℕ} (h₁ : l≤b) (h₂ : b+n≤r) :
      ¬ (interior cuts b n).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨hm,hx'⟩ := Finset.mem_filter.mp hx
    rcases hc x hm with hh | hh <;> omega
  have either {b n : ℕ} (h : ¬ (interior {l,r} b n).Nonempty) (hn : 0<n) :
      (l≤b ∧ b+n≤r) ∨ b+n≤l ∨ r≤b := by
    have hn₁ : ¬(b<l ∧ l<b+n) := fun h' => h ⟨l,Finset.mem_filter.mpr ⟨by simp,h'⟩⟩
    have hn₂ : ¬(b<r ∧ r<b+n) := fun h' => h ⟨r,Finset.mem_filter.mpr ⟨by simp,h'⟩⟩
    omega
  induction p generalizing base with
  | leaf h => rfl
  | unit h p ih =>
    by_cases hcut : (interior {l,r} base p.yield.length).Nonempty
    · simpa only [locations,hcut,mono hcut,if_true] using ih base
    · rcases either hcut (List.length_pos_of_ne_nil p.yield_ne_nil) with hin | hout
      · simp only [locations,hcut,no_inside hin.1 hin.2,if_false]
      · exact (outside_has_no_selected short cuts (.unit h p) hout).trans
          (outside_has_no_selected short {l,r} (.unit h p) hout).symm
  | fork h p q ih₁ ih₂ =>
    by_cases hcut : (interior {l,r} base (p.yield.length+q.yield.length)).Nonempty
    · simp only [locations,hcut,mono hcut,if_true,List.filter_append,ih₁,ih₂]
    · have hp := List.length_pos_of_ne_nil p.yield_ne_nil
      rcases either hcut (by omega) with hin | hout
      · simp only [locations,hcut,no_inside hin.1 hin.2,if_false]
      · have ho :
          base+(.fork h p q : Parse G _).yield.length ≤ l ∨ r≤base := by
          simpa only [Parse.yield,List.length_append] using hout
        exact (outside_has_no_selected short cuts (.fork h p q) ho).trans
          (outside_has_no_selected short {l,r} (.fork h p q) ho).symm

end P11.FixedTyping.BinaryCFG.CutFrontier
