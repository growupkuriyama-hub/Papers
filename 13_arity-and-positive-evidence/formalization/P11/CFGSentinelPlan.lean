import P11.BinaryCFG
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Disjoint seed positions and independently replaceable gap
fringes in a positive binary CFG. Gap 0 precedes the first seed;
gap i+1 follows seed i. Empty gaps are retained. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A}

/-- Before and after derivations have the very same nonterminal. -/
structure Swap (G : BinaryCFG N A) (X : N) where
  before : Parse G X
  after : Parse G X

def Swap.choose {X : N} (s : Swap G X) (change : Bool) : Parse G X :=
  if change then s.after else s.before

abbrev Slot (G : BinaryCFG N A) := Σ X, Swap G X

def Slot.word (s : Slot G) (change : Bool) : List A :=
  (s.2.choose change).yield

/-- A normalized nonempty antichain cut: only paths to selected
occurrences remain. A maximal hanging subtree is a single gap slot,
not a separate slot per leaf. -/
inductive Plan (G : BinaryCFG N A) : N → Type _ where
  | seed {X} : Swap G X → Plan G X
  | unit {X Y} : G.single X Y → Plan G Y → Plan G X
  | left {X Y Z} : G.pair X Y Z → Plan G Y → Swap G Z → Plan G X
  | right {X Y Z} : G.pair X Y Z → Swap G Y → Plan G Z → Plan G X
  | both {X Y Z} : G.pair X Y Z → Plan G Y → Plan G Z → Plan G X

/-- Group slots by consecutive seed occurrences, even when one gap
has no slots. Starting and ending fringes are kept separately. -/
structure Layout (G : BinaryCFG N A) where
  front : List (Slot G)
  first : Slot G
  middle : List (List (Slot G) × Slot G)
  back : List (Slot G)

namespace Layout

def gapWord (ss : List (Slot G)) (change : Bool) : List A :=
  ss.flatMap (fun s => s.word change)

theorem gapWord_append (p q : List (Slot G)) (change : Bool) :
    gapWord (p ++ q) change = gapWord p change ++ gapWord q change := List.flatMap_append

def body (change : ℕ → Bool) (install : Bool) :
    List (List (Slot G) × Slot G) → ℕ → List A
  | [], _ => []
  | (g,s)::xs, i => gapWord g (change i) ++ s.word install ++ body change install xs (i+1)

def word (w : Layout G) (change : ℕ → Bool) (install : Bool) (i : ℕ) : List A :=
  gapWord w.front (change i) ++ w.first.word install ++ body change install w.middle (i+1) ++
    gapWord w.back (change (i+1+w.middle.length))

theorem body_append (change : ℕ → Bool) (install : Bool)
    (p q : List (List (Slot G) × Slot G)) (i : ℕ) :
    body change install (p ++ q) i =
      body change install p i ++ body change install q (i+p.length) := by
  induction p generalizing i with
  | nil => simp [body]
  | cons x xs ih =>
    obtain ⟨g,s⟩ := x
    simp only [List.cons_append, body, ih, List.length_cons, List.append_assoc]
    rw [show i+1+xs.length = i+(xs.length+1) by omega]

theorem gapWord_length_le (ss : List (Slot G)) {T : ℕ}
    (h : ∀ s ∈ ss, (s.word true).length ≤ T) :
    (gapWord ss true).length ≤ ss.length*T := by
  induction ss with
  | nil => simp [gapWord]
  | cons s ss ih =>
    have hs := h s (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [gapWord, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul] at *
    omega

end Layout

namespace Plan

variable {X : N}

def layout : {X : N} → Plan G X → Layout G
  | _, .seed (X := X) s => ⟨[], ⟨X,s⟩, [], []⟩
  | _, .unit _ m => m.layout
  | _, .left (Z := Z) _ m s =>
    let w := m.layout
    { w with back := w.back ++ [⟨Z,s⟩] }
  | _, .right (Y := Y) _ s m =>
    let w := m.layout
    { w with front := ⟨Y,s⟩ :: w.front }
  | _, .both _ m n =>
    let w := m.layout
    let v := n.layout
    ⟨w.front, w.first, w.middle ++ (w.back ++ v.front,v.first) :: v.middle,v.back⟩

/-- Build a genuine derivation for every choice of gaps. The
choice on all slots within one gap is shared, and choices at
different gaps are independent. -/
def replay (change : ℕ → Bool) (install : Bool) : {X : N} → Plan G X → ℕ → Parse G X
  | _, .seed s, _ => s.choose install
  | _, .unit h m, i => .unit h (m.replay change install i)
  | _, .left h m s, i =>
    .fork h (m.replay change install i) (s.choose (change (i+1+m.layout.middle.length)))
  | _, .right h s m, i => .fork h (s.choose (change i)) (m.replay change install i)
  | _, .both h m n, i =>
    .fork h (m.replay change install i) (n.replay change install (i+1+m.layout.middle.length))

theorem replay_yield (m : Plan G X) (change : ℕ → Bool) (install : Bool) (i : ℕ) :
    (m.replay change install i).yield = m.layout.word change install i := by
  induction m generalizing i with
  | seed s => simp [replay, layout, Layout.word, Layout.body, Layout.gapWord, Slot.word]
  | unit _ _ ih => exact ih i
  | left _ m s ih =>
    simp [replay, layout, Parse.yield, ih, Layout.word, Layout.gapWord_append,
      Layout.gapWord, Slot.word, List.append_assoc]
  | right _ s m ih =>
    simp [replay, layout, Parse.yield, ih, Layout.word, Layout.gapWord, Slot.word, List.append_assoc]
  | both _ m n ih₁ ih₂ =>
    simp only [replay, layout, Parse.yield, ih₁, ih₂, Layout.word, Layout.body_append,
      Layout.body, Layout.gapWord_append, List.length_append, List.length_cons,
      List.append_assoc]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem word_mem_lang (m : Plan G X) (hX : X ∈ G.initial)
    (change : ℕ → Bool) (install : Bool) (i : ℕ) :
    FreeMonoid.ofList (m.layout.word change install i) ∈ G.lang := by
  rw [← replay_yield]
  exact (m.replay change install i).mem_lang hX

def original : {X : N} → Plan G X → Parse G X
  | _, .seed s => s.before
  | _, .unit h m => .unit h m.original
  | _, .left h m s => .fork h m.original s.before
  | _, .right h s m => .fork h s.before m.original
  | _, .both h m n => .fork h m.original n.original

theorem replay_original (m : Plan G X) (i : ℕ) :
    m.replay (fun _ => false) false i = m.original := by
  induction m generalizing i <;> simp [replay, original, Swap.choose, *]

/-- Every exterior side has at most one slot per node of the
corresponding extreme path. Every interior gap crosses just one
fork and is a suffix fringe on the left plus a prefix on the right. -/
theorem fringe_bound (m : Plan G X) :
    m.layout.front.length ≤ m.original.height ∧ m.layout.back.length ≤ m.original.height ∧
    ∀ g ∈ m.layout.middle, g.1.length ≤ 2*m.original.height := by
  induction m with
  | seed s => simp [layout, original]
  | unit _ m ih =>
    obtain ⟨hl,hr,hm⟩ := ih
    refine ⟨?_,?_,?_⟩
    · change m.layout.front.length ≤ m.original.height+1
      omega
    · change m.layout.back.length ≤ m.original.height+1
      omega
    · intro g hg
      have := hm g hg
      change g.1.length ≤ 2*(m.original.height+1)
      omega
  | left _ m s ih =>
    obtain ⟨hl,hr,hm⟩ := ih
    simp only [layout, original, replay, Swap.choose, Bool.false_eq_true, ↓reduceIte,
      Parse.height, List.length_append, List.length_singleton] at *
    refine ⟨by omega,by omega,?_⟩
    intro g hg
    have := hm g hg
    omega
  | right _ s m ih =>
    obtain ⟨hl,hr,hm⟩ := ih
    simp only [layout, original, replay, Swap.choose, Bool.false_eq_true, ↓reduceIte,
      Parse.height, List.length_cons] at *
    refine ⟨by omega,by omega,?_⟩
    intro g hg
    have := hm g hg
    omega
  | both _ m n ih₁ ih₂ =>
    obtain ⟨hl,hr,hm⟩ := ih₁
    obtain ⟨kl,kr,km⟩ := ih₂
    simp only [layout, original, replay, Parse.height] at *
    refine ⟨by omega,?_ ,?_⟩
    · omega
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · have := hm g h
        omega
      · rcases List.mem_cons.mp h with h | h
        · subst g
          simp only [List.length_append]
          omega
        · have := km g h
          omega

end Plan

end P11.FixedTyping.BinaryCFG
