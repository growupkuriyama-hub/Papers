import P11.CFGSharedPeriods

/-! Attach absolute, zero-based word positions to marked occurrences.
The coordinates are computed in the *original* parse and survive
retaining a subset of the marks. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

abbrev Located (G : BinaryCFG N A) := ℕ × Slot G

def Located.width (z : Located G) : ℕ := z.2.2.before.yield.length

theorem Located.width_pos (z : Located G) : 0 < z.width := by
  exact List.length_pos_of_ne_nil z.2.2.before.yield_ne_nil

namespace Mark

def locations : {X : N} → {p : Parse G X} → Mark G p → ℕ → List (Located G)
  | X, _, .atRoot p q, i => [(i,⟨X,⟨p,q⟩⟩)]
  | _, _, .unit m, i => locations m i
  | _, _, .left m, i => locations m i
  | _, _, .right (p := p) m, i => locations m (i+p.yield.length)
  | _, _, .both (p := p) m n, i => locations m i ++ locations n (i+p.yield.length)

theorem locations_selected {p : Parse G X} (m : Mark G p) (i : ℕ) :
    (m.locations i).map Prod.snd = m.selected := by
  induction m generalizing i <;> simp [locations,selected, *]

theorem locations_length {p : Parse G X} (m : Mark G p) (i : ℕ) :
    (m.locations i).length = m.selected.length := by
  rw [← m.locations_selected i,List.length_map]

theorem location_bounds {p : Parse G X} (m : Mark G p) (i : ℕ) {z : Located G}
    (hz : z ∈ m.locations i) : i ≤ z.1 ∧ z.1+z.width ≤ i+p.yield.length := by
  induction m generalizing i with
  | atRoot p q =>
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨le_rfl,le_rfl⟩
  | unit _ ih => exact ih i hz
  | left _ ih =>
    have hh := ih i hz
    simp only [Parse.yield,List.length_append]
    omega
  | right _ ih =>
    have hh := ih _ hz
    simp only [Parse.yield,List.length_append]
    omega
  | both _ _ ih₁ ih₂ =>
    rcases List.mem_append.mp hz with h | h
    · have hh := ih₁ i h
      simp only [Parse.yield,List.length_append]
      omega
    · have hh := ih₂ _ h
      simp only [Parse.yield,List.length_append]
      omega

theorem location_disjoint {p : Parse G X} (m : Mark G p) (i : ℕ) :
    (m.locations i).Pairwise (fun z w => z.1+z.width ≤ w.1) := by
  induction m generalizing i with
  | atRoot => simp [locations]
  | unit _ ih => exact ih _
  | left _ ih => exact ih _
  | right _ ih => exact ih _
  | both m n ih₁ ih₂ =>
    simp only [locations,List.pairwise_append]
    refine ⟨ih₁ _,ih₂ _,?_⟩
    intro z hz w hw
    exact (m.location_bounds i hz).2.trans (n.location_bounds _ hw).1

theorem locations_strict {p : Parse G X} (m : Mark G p) (i : ℕ) :
    ((m.locations i).map Prod.fst).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (m.location_disjoint i).imp (fun {z w} h => (Nat.lt_add_of_pos_right z.width_pos).trans_le h)

end Mark

theorem filterAt_map (f : ℕ → Bool) {B C : Type*} (g : B → C) (xs : List B) (i : ℕ) :
    filterAt f (xs.map g) i = (filterAt f xs i).map g := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases h : f i <;> simp [filterAt,h,ih]

namespace Mark

theorem locations_keepAt {p : Parse G X} (m : Mark G p) (f : ℕ → Bool) (i off : ℕ) :
    ((m.keepAt f i).map (fun m' => m'.locations off)).getD [] = filterAt f (m.locations off) i := by
  induction m generalizing i off with
  | atRoot p z =>
    cases h : f i <;> simp [keepAt,locations,filterAt,h]
  | unit m ih =>
    cases h : keepAt f m i <;> simpa [keepAt,locations,h] using ih i off
  | left m ih =>
    cases h : keepAt f m i <;> simpa [keepAt,locations,h] using ih i off
  | right m ih =>
    cases h : keepAt f m i <;> simpa [keepAt,locations,h] using ih i _
  | both m n ih₁ ih₂ =>
    have hl := m.locations_length off
    cases h₁ : keepAt f m i <;> cases h₂ : keepAt f n (i+m.selected.length) <;>
      simpa [keepAt,locations,h₁,h₂,filterAt_append,hl] using
        congrArg₂ List.append (ih₁ i off) (ih₂ (i+m.selected.length) _)

theorem retain_located_pair {p : Parse G X} (m : Mark G p) (off : ℕ)
    {pre mid post : List (Located G)} {x y : Located G}
    (h : m.locations off = pre ++ [x] ++ mid ++ [y] ++ post) :
    ∃ m' : Mark G p, m'.locations off = [x,y] := by
  let f := fun j => decide (j=pre.length ∨ j=pre.length+1+mid.length)
  have hh := m.locations_keepAt f 0 off
  rw [h,filterAt_pair pre mid post x y] at hh
  cases he : m.keepAt f 0 with
  | none => simp [he] at hh
  | some m' => exact ⟨m',by simpa only [he,Option.map_some,Option.getD_some] using hh⟩

end Mark

namespace Layout

def SlotWidth (v : Slot G) : ℕ := v.2.before.yield.length

@[simp] theorem word_false_length (v : Slot G) : (v.word false).length = SlotWidth v := rfl

def bodyWidth : List (Frame G) → ℕ
  | [] => 0
  | x::xs => (oldGap x.1).length + SlotWidth x.2 + bodyWidth xs

theorem bodyWidth_length (xs : List (Frame G)) (i : ℕ) :
    (seedBody (fun _ => false) xs i).length = bodyWidth xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp only [seedBody,List.length_append,word_false_length,ih,bodyWidth]

def bodyPositions : List (Frame G) → ℕ → List (Located G)
  | [], _ => []
  | x::xs, i =>
    let j := i+(oldGap x.1).length
    (j,x.2) :: bodyPositions xs (j+SlotWidth x.2)

def locations (w : Layout G) (i : ℕ) : List (Located G) :=
  let j := i+(oldGap w.front).length
  (j,w.first) :: bodyPositions w.middle (j+SlotWidth w.first)

theorem bodyPositions_append (l r : List (Frame G)) (i : ℕ) :
    bodyPositions (l++r) i = bodyPositions l i ++ bodyPositions r (i+bodyWidth l) := by
  induction l generalizing i with
  | nil => simp [bodyPositions,bodyWidth]
  | cons x xs ih =>
    simp only [List.cons_append,bodyPositions,bodyWidth,ih,Nat.add_assoc]

end Layout

namespace Mark

/-- The cursor over the old layout reads exactly the original
absolute start coordinates, including after arbitrary mark removal. -/
theorem compile_locations {p : Parse G X} (m : Mark G p) {T : ℕ}
    (short : ShortChoice G T) (i : ℕ) :
    (m.compile short).layout.locations i = m.locations i := by
  induction m generalizing i with
  | atRoot => rfl
  | unit _ ih => exact ih _
  | left _ ih => exact ih _
  | @right X Y Z h p q m ih =>
    change (m.right (h := h) |>.compile short).layout.locations i = m.locations (i+p.yield.length)
    rw [← ih (i+p.yield.length)]
    simp [compile, Plan.layout, locations, Layout.locations, Layout.oldGap, Layout.gapWord,
      Slot.word,Swap.choose,Nat.add_assoc]
  | @both X Y Z h p q m n ih₁ ih₂ =>
    rw [show Mark.locations (.both (h := h) m n) i =
      m.locations i ++ n.locations (i+p.yield.length) from rfl, ← ih₁ i, ← ih₂]
    have hx : p.yield =
        (m.compile short).layout.seedWord (fun _ => false) 0 := by
      rw [← Plan.replaySeeds_yield _, Plan.replaySeeds_all_old, m.compile_original]
    have hw : p.yield.length =
        (Layout.oldGap (m.compile short).layout.front).length +
        Layout.SlotWidth (m.compile short).layout.first +
        Layout.bodyWidth (m.compile short).layout.middle +
        (Layout.oldGap (m.compile short).layout.back).length := by
      rw [hx]
      simp only [Layout.seedWord,List.length_append,Layout.word_false_length,Layout.bodyWidth_length]
    simp only [compile,Plan.layout,Layout.locations,Layout.bodyPositions_append,
      Layout.bodyPositions,List.cons_append,Layout.oldGap_append,List.length_append,hw,Nat.add_assoc]

end Mark
end P11.FixedTyping.BinaryCFG
