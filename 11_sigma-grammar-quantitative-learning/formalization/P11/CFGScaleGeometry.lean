import P11.CFGGridSelection

/-! A contiguous list of old gaps has weight exactly the
physical distance between its endpoints. This is an assertion
about the original parse, not about sizes after shortening. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

/-- Inclusive list of prefix positions, starting at the first anchor. -/
def prefixPositions : List ℕ → ℕ → List ℕ
  | [], i => [i]
  | x::xs, i => i :: prefixPositions xs (i+x)

theorem prefixPositions_mem_sum (xs : List ℕ) (off j : ℕ) (hj : j≤xs.length) :
    off+(xs.take j).sum ∈ prefixPositions xs off := by
  induction xs generalizing off j with
  | nil => simp [prefixPositions]
  | cons x xs ih =>
    cases j with
    | zero => simp [prefixPositions]
    | succ j =>
      have hj' : j≤xs.length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hj
      exact List.mem_cons_of_mem _ (by
        simpa only [List.take_succ_cons,List.sum_cons,Nat.add_assoc] using ih (off+x) j hj')

/-- Endpoint distance of the selected consecutive interval, with
the original left and right positions kept in the enumeration. -/
theorem interval_weight_is_distance (xs : List ℕ) (off i j : ℕ)
    (hij : i<j) (hj : j≤xs.length) :
    ((xs.take j).drop i).sum ∈ distances (prefixPositions xs off) := by
  induction xs generalizing off i j with
  | nil => simp at hj; omega
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j≤xs.length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hj
      cases i with
      | zero =>
        simp only [List.take_succ_cons,List.drop_zero,List.sum_cons,prefixPositions]
        have hf := prefixPositions_mem_sum xs (off+x) j hj'
        have hp : (off,off+x+(xs.take j).sum) ∈
            orderedPairs (off::prefixPositions xs (off+x)) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨_,hf,rfl⟩)
        exact (show off+x+(xs.take j).sum-off = x+(xs.take j).sum from by omega) ▸ pair_gap_mem hp
      | succ i =>
        have hp := ih (off+x) i j (Nat.lt_of_succ_lt_succ hij) hj'
        obtain ⟨⟨a,b⟩,ha,hb⟩ := List.mem_map.mp hp
        simp only [List.take_succ_cons,List.drop_succ_cons,prefixPositions]
        exact List.mem_map.mpr ⟨(a,b),List.mem_append_right _ ha,hb⟩

theorem weight_is_distance (xs : List ℕ) (off d : ℕ) (h : d ∈ xs) :
    d ∈ distances (prefixPositions xs off) := by
  induction xs generalizing off with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simpa only [List.take_succ_cons,List.take_zero,List.drop_zero,List.sum_cons,
        List.sum_nil,Nat.add_zero] using
        interval_weight_is_distance (d::xs) off 0 1 (by decide) (by simp)
    · obtain ⟨⟨a,b⟩,ha,hb⟩ := List.mem_map.mp (ih (off+x) h)
      exact List.mem_map.mpr ⟨(a,b),List.mem_append_right _ ha,hb⟩

namespace Layout

def gapWeights (w : Layout G) (b : ℕ) : List ℕ :=
  w.middle.map (fun x => (oldGap x.1).length+b)

theorem locations_prefixPositions (w : Layout G) (i b : ℕ)
    (h : ∀ x ∈ w.anchors, SlotWidth x = b) :
    (w.locations i).map Prod.fst =
      prefixPositions (w.gapWeights b) (i+(oldGap w.front).length) := by
  have hbody (xs : List (Frame G)) (off : ℕ)
      (h : ∀ x ∈ xs, SlotWidth x.2=b) :
      off :: (bodyPositions xs (off+b)).map Prod.fst =
        prefixPositions (xs.map (fun x => (oldGap x.1).length+b)) off := by
    induction xs generalizing off with
    | nil => rfl
    | cons x xs ih =>
      have h₁ := h x (by simp)
      have h₂ := ih (off+b+(oldGap x.1).length) (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have he : off+(oldGap x.1).length+b = off+b+(oldGap x.1).length := by omega
      simp only [bodyPositions,List.map_cons,prefixPositions,h₁,h₂,← Nat.add_assoc,he]
  have hf := h w.first (by simp [anchors])
  simp only [locations,List.map_cons,hf,gapWeights]
  exact hbody w.middle _ (fun x hx => h x.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)))

theorem interval_weight_mem (w : Layout G) (b i j : ℕ)
    (h : ∀ x ∈ w.anchors, SlotWidth x=b)
    (hij : i<j) (hj : j≤w.middle.length) :
    ((((w.middle.take j).drop i).map (fun x => (oldGap x.1).length+b)).sum) ∈
      distances ((w.locations 0).map Prod.fst) := by
  rw [w.locations_prefixPositions 0 b h]
  have ht : j≤(w.gapWeights b).length := by simpa only [gapWeights,List.length_map] using hj
  simpa only [gapWeights,← List.map_take,← List.map_drop] using
    interval_weight_is_distance (w.gapWeights b) (0+(oldGap w.front).length) i j hij ht

theorem gap_weight_mem (w : Layout G) (b : ℕ) (h : ∀ x ∈ w.anchors, SlotWidth x=b)
    {x : Frame G} (hx : x ∈ w.middle) :
    (oldGap x.1).length+b ∈ distances ((w.locations 0).map Prod.fst) := by
  rw [w.locations_prefixPositions 0 b h]
  exact weight_is_distance (w.gapWeights b) _ _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

end Layout

theorem orderedPair_of_strict_mem {l : List ℕ} (hs : l.Pairwise (· < ·)) {x y : ℕ}
    (hx : x ∈ l) (hy : y ∈ l) (hlt : x<y) : (x,y) ∈ orderedPairs l := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    obtain ⟨hz,hzs⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hx with he | hx'
    · rcases List.mem_cons.mp hy with he' | hy'
      · omega
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨y,hy',by rw [he]⟩)
    · rcases List.mem_cons.mp hy with he | hy'
      · have hn := hz x hx'
        omega
      · exact List.mem_append_right _ (ih hzs hx' hy')

theorem distances_of_strict_subset {l r : List ℕ} (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (hs : ∀ x ∈ l, x ∈ r) : ∀ d ∈ distances l, d ∈ distances r := by
  intro d hd
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hd
  obtain ⟨pre,mid,post,he⟩ := mem_orderedPairs.mp hxy
  have hlt := orderedPairs_rel hl hxy
  have hx : x ∈ l := by rw [he]; simp
  have hy : y ∈ l := by rw [he]; simp
  exact pair_gap_mem (orderedPair_of_strict_mem hr (hs x hx) (hs y hy) hlt)

end P11.FixedTyping.BinaryCFG
