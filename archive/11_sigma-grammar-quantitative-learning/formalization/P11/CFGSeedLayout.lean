import P11.CFGSeedReplace

/-! Select individual seed alternatives by left-to-right index.
The old gap words never change in this construction. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

namespace Layout

abbrev Frame (G : BinaryCFG N A) := List (Slot G) × Slot G

def anchors (w : Layout G) : List (Slot G) := w.first :: w.middle.map Prod.snd

def oldGap (xs : List (Slot G)) : List A := gapWord xs false

def seedBody (pick : ℕ → Bool) : List (Frame G) → ℕ → List A
  | [], _ => []
  | x::xs, i => oldGap x.1 ++ x.2.word (pick i) ++ seedBody pick xs (i+1)

def seedWord (w : Layout G) (pick : ℕ → Bool) (i : ℕ) : List A :=
  oldGap w.front ++ w.first.word (pick i) ++ seedBody pick w.middle (i+1) ++ oldGap w.back

theorem seedBody_append (f : ℕ → Bool) (p q : List (Frame G)) (i : ℕ) :
    seedBody f (p++q) i = seedBody f p i ++ seedBody f q (i+p.length) := by
  induction p generalizing i with
  | nil => simp [seedBody]
  | cons x xs ih =>
    simp only [List.cons_append,seedBody,ih,List.length_cons,List.append_assoc]
    rw [show i+1+xs.length=i+(xs.length+1) by omega]

theorem oldGap_append (xs ys : List (Slot G)) :
    oldGap (xs++ys) = oldGap xs ++ oldGap ys := gapWord_append xs ys false

theorem seedWord_all_old (w : Layout G) (i : ℕ) :
    w.seedWord (fun _ => false) i = w.word (fun _ => false) false i := by
  have h (xs : List (Frame G)) (j : ℕ) :
      seedBody (fun _ => false) xs j = body (fun _ => false) false xs j := by
    induction xs generalizing j with
    | nil => rfl
    | cons x xs ih =>
      cases x
      simp [seedBody,body,oldGap,ih]
  simp [seedWord,word,oldGap,h]

theorem seedBody_contains_gap (xs : List (Frame G)) (i : ℕ) (f : ℕ → Bool)
    {x : Frame G} (hx : x ∈ xs) {a : A} (ha : a ∈ oldGap x.1) :
    a ∈ seedBody f xs i := by
  induction xs generalizing i with
  | nil => cases hx
  | cons b xs ih =>
    rw [seedBody]
    rcases List.mem_cons.mp hx with h | h
    · subst b
      exact List.mem_append_left _ (List.mem_append_left _ ha)
    · exact List.mem_append_right _ (ih (i+1) h)

theorem seedGap_pure {a : A} (w : Layout G)
    (h : ∀ b ∈ w.seedWord (fun _ => false) 0, b=a) :
    (∀ b ∈ oldGap w.front, b=a) ∧ (∀ b ∈ oldGap w.back, b=a) ∧
      ∀ x ∈ w.middle, ∀ b ∈ oldGap x.1, b=a := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    exact h b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  · intro b hb
    exact h b (List.mem_append_right _ hb)
  · intro x hx b hb
    exact h b (List.mem_append_left _ (List.mem_append_right _
      (seedBody_contains_gap w.middle 1 _ hx hb)))

end Layout

namespace Plan

def replaySeeds (f : ℕ → Bool) : {X : N} → Plan G X → ℕ → Parse G X
  | _, .seed s, i => s.choose (f i)
  | _, .unit h m, i => .unit h (replaySeeds f m i)
  | _, .left h m s, i => .fork h (replaySeeds f m i) s.before
  | _, .right h s m, i => .fork h s.before (replaySeeds f m i)
  | _, .both h m n, i =>
    .fork h (replaySeeds f m i) (replaySeeds f n (i+1+m.layout.middle.length))

theorem replaySeeds_yield (m : Plan G X) (f : ℕ → Bool) (i : ℕ) :
    (m.replaySeeds f i).yield = m.layout.seedWord f i := by
  induction m generalizing i with
  | seed s => simp [replaySeeds,layout,Layout.seedWord,Layout.seedBody,
      Layout.oldGap,Layout.gapWord,Slot.word]
  | unit _ _ ih => exact ih i
  | left _ m s ih => simp [replaySeeds,layout,Parse.yield,ih,Layout.seedWord,
      Layout.oldGap_append,Layout.oldGap,Layout.gapWord,Slot.word,Swap.choose,List.append_assoc]
  | right _ s m ih => simp [replaySeeds,layout,Parse.yield,ih,Layout.seedWord,
      Layout.oldGap,Layout.gapWord,Slot.word,Swap.choose,List.append_assoc]
  | both _ m n ih₁ ih₂ =>
    simp only [replaySeeds,layout,Parse.yield,ih₁,ih₂,Layout.seedWord,Layout.seedBody_append,
      Layout.seedBody,Layout.oldGap_append,List.length_append,List.length_cons,List.append_assoc]

theorem replaySeeds_all_old (m : Plan G X) (i : ℕ) :
    m.replaySeeds (fun _ => false) i = m.original := by
  induction m generalizing i <;> simp [replaySeeds,original,Swap.choose, *]

end Plan

namespace Mark

/-- Preserve the selected occurrences, changing only their
candidate replacement derivations. -/
def candidates (alt : {Y : N} → Parse G Y → Parse G Y) :
    {X : N} → {p : Parse G X} → Mark G p → Mark G p
  | _, _, .atRoot p _ => .atRoot p (alt p)
  | _, _, .unit m => .unit (candidates alt m)
  | _, _, .left m => .left (candidates alt m)
  | _, _, .right m => .right (candidates alt m)
  | _, _, .both m n => .both (candidates alt m) (candidates alt n)

def Slot.useAlt (alt : {Y : N} → Parse G Y → Parse G Y) (v : Slot G) : Slot G :=
  ⟨v.1,⟨v.2.before,alt v.2.before⟩⟩

theorem selected_candidates {p : Parse G X} (m : Mark G p)
    (alt : {Y : N} → Parse G Y → Parse G Y) :
    (m.candidates alt).selected = m.selected.map (Slot.useAlt alt) := by
  induction m with
  | atRoot => rfl
  | unit _ ih => exact ih
  | left _ ih => exact ih
  | right _ ih => exact ih
  | both _ _ hp hq => simp [candidates,selected,hp,hq]

theorem replaySeeds_length {p : Parse G X} (m : Mark G p) {T : ℕ}
    (short : ShortChoice G T) (f : ℕ → Bool) (i : ℕ)
    (h : ∀ s ∈ m.selected, s.2.after.yield.length ≤ s.2.before.yield.length) :
    ((m.compile short).replaySeeds f i).yield.length ≤ p.yield.length := by
  induction m generalizing i with
  | @atRoot X l r =>
    cases hf : f i
    · simp [compile,Plan.replaySeeds,hf,Swap.choose]
    · simpa [compile,Plan.replaySeeds,hf,Swap.choose] using h ⟨X,⟨l,r⟩⟩ (by simp [selected])
  | unit _ ih => exact ih i h
  | left _ ih =>
    simp only [compile,Plan.replaySeeds,Parse.yield,List.length_append]
    exact Nat.add_le_add_right (ih i h) _
  | right _ ih =>
    simp only [compile,Plan.replaySeeds,Parse.yield,List.length_append]
    exact Nat.add_le_add_left (ih i h) _
  | both _ _ ih₁ ih₂ =>
    simp only [compile,Plan.replaySeeds,Parse.yield,List.length_append]
    exact Nat.add_le_add
      (ih₁ i (fun s hs => h s (List.mem_append_left _ hs)))
      (ih₂ _ (fun s hs => h s (List.mem_append_right _ hs)))

end Mark

end P11.FixedTyping.BinaryCFG
