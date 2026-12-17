import P11.CFGIndependentMarks

/-! Seed sites and intervening gaps have independent masks. Both
operations produce one genuine grammar derivation, with all positions
interpreted in the unchanged source plan. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

namespace Layout

def mixedBody (gap seed : ℕ → Bool) : List (Frame G) → ℕ → List A
  | [], _ => []
  | x::xs, i => gapWord x.1 (gap i) ++ x.2.word (seed i) ++ mixedBody gap seed xs (i+1)

def mixedWord (w : Layout G) (gap seed : ℕ → Bool) (i : ℕ) : List A :=
  gapWord w.front (gap i) ++ w.first.word (seed i) ++ mixedBody gap seed w.middle (i+1) ++
    gapWord w.back (gap (i+1+w.middle.length))

theorem mixedBody_append (gap seed : ℕ → Bool) (p q : List (Frame G)) (i : ℕ) :
    mixedBody gap seed (p++q) i =
      mixedBody gap seed p i ++ mixedBody gap seed q (i+p.length) := by
  induction p generalizing i with
  | nil => simp [mixedBody]
  | cons x xs ih =>
    simp only [List.cons_append,mixedBody,ih,List.length_cons,List.append_assoc]
    rw [show i+1+xs.length=i+(xs.length+1) by omega]

end Layout

namespace Plan

def replayMixed (gap seed : ℕ → Bool) : {X : N} → Plan G X → ℕ → Parse G X
  | _, .seed s, i => s.choose (seed i)
  | _, .unit h m, i => .unit h (replayMixed gap seed m i)
  | _, .left h m s, i =>
    .fork h (replayMixed gap seed m i) (s.choose (gap (i+1+m.layout.middle.length)))
  | _, .right h s m, i => .fork h (s.choose (gap i)) (replayMixed gap seed m i)
  | _, .both h m n, i =>
    .fork h (replayMixed gap seed m i) (replayMixed gap seed n (i+1+m.layout.middle.length))

theorem replayMixed_yield (p : Plan G X) (gap seed : ℕ → Bool) (i : ℕ) :
    (p.replayMixed gap seed i).yield = p.layout.mixedWord gap seed i := by
  induction p generalizing i with
  | seed s => simp [replayMixed,layout,Layout.mixedWord,Layout.mixedBody,Layout.gapWord,Slot.word]
  | unit _ _ ih => exact ih i
  | left _ m s ih =>
    simp [replayMixed,layout,Parse.yield,ih,Layout.mixedWord,
      Layout.gapWord_append,Layout.gapWord,Slot.word,List.append_assoc]
  | right _ s m ih =>
    simp [replayMixed,layout,Parse.yield,ih,Layout.mixedWord,
      Layout.gapWord_append,Layout.gapWord,Slot.word,List.append_assoc]
  | both _ m n ih₁ ih₂ =>
    simp only [replayMixed,layout,Parse.yield,ih₁,ih₂,Layout.mixedWord,Layout.mixedBody_append,
      Layout.mixedBody,Layout.gapWord_append,List.length_append,List.length_cons,List.append_assoc]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem replayMixed_all_old (p : Plan G X) (i : ℕ) :
    p.replayMixed (fun _ => false) (fun _ => false) i = p.original := by
  induction p generalizing i <;> simp [replayMixed,original,Swap.choose, *]

end Plan

namespace Mark

/-- A family of proposed replacements can be installed as individually
selected seed slots while shortening independently selected actual
subtrees in every gap. The layout word is certified to be derived. -/
theorem paired_replay {p : Parse G X} (m : Mark G p) {T : ℕ} (short : ShortChoice G T)
    (gap seed : ℕ → Bool) (i : ℕ) :
    ∃ q : Parse G X, q.yield = (m.compile short).layout.mixedWord gap seed i :=
  ⟨(m.compile short).replayMixed gap seed i,(m.compile short).replayMixed_yield gap seed i⟩

end Mark


/-- One occurrence with a fixed target label. The context witnesses
that the occurrence really comes from the common source parse. -/
structure BatchSite (p : Parse G X) (Y : N) where
  before : Parse G Y
  context : ParseContext G Y X
  original : context.plug before = p

namespace BatchSite

variable {Y : N} {p : Parse G X}

def location (alt : Parse G Y) (base : ℕ) (e : BatchSite p Y) : Located G :=
  (base+e.context.prefixWord.length,⟨Y,⟨e.before,alt⟩⟩)

/-- Install the same chosen derivation at any subcollection of
ordered disjoint occurrences of its label. The surrounding slots
retain independently selectable ordinary shortenings. -/
theorem same_alternative (alt : Parse G Y) (base : ℕ)
    (xs : List (BatchSite p Y)) (h₀ : xs ≠ [])
    (hd : xs.Pairwise (fun a b => a.context.prefixWord.length + a.before.yield.length ≤
      b.context.prefixWord.length)) {T : ℕ} (short : ShortChoice G T) :
    ∃ m : Mark G p,
      m.locations base=xs.map (location alt base) ∧
      (∀ v ∈ (m.compile short).layout.anchors, v.word true=alt.yield) ∧
      ∀ gap seed : ℕ → Bool, ∃ q : Parse G X,
        q.yield=(m.compile short).layout.mixedWord gap seed 0 := by
  have hn : xs.map (location alt base) ≠ [] := by cases xs <;> simp_all
  have hp : (xs.map (location alt base)).Pairwise (fun a b => a.1+a.width≤b.1) := by
    rw [List.pairwise_map]
    exact hd.imp (fun {a b} h => by
      change (base+a.context.prefixWord.length)+a.before.yield.length ≤ base+b.context.prefixWord.length
      omega)
  obtain ⟨m,hm⟩ := Mark.pack_ordered_locations base _ hn hp (by
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨e.context,e.original,rfl⟩)
  refine ⟨m,hm,?_,fun gap seed => m.paired_replay short gap seed 0⟩
  intro v hv
  change v ∈ (m.compile short).layout.first :: (m.compile short).layout.middle.map Prod.snd at hv
  rw [m.compile_selected, ← m.locations_selected base, hm, List.map_map] at hv
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
  rfl

end BatchSite
end P11.FixedTyping.BinaryCFG
