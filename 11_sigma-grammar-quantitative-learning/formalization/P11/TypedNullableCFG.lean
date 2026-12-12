import P11.NullableCFGThickness

/-! Type refinement and pruning of the four word-CFG production forms.
A retained label has both a terminal derivation and a reaching context. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid

variable {N A M : Type*} [Monoid M] {G : NullableBinaryCFG N A}

def typed (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) :
    NullableBinaryCFG (N × M) A where
  initial := {X | X.1 ∈ G.initial}
  empty X := G.empty X.1 ∧ X.2 = 1
  terminal X a := G.terminal X.1 a ∧ X.2 = s (of a)
  single X Y := G.single X.1 Y.1 ∧ X.2 = Y.2
  pair X Y Z := G.pair X.1 Y.1 Z.1 ∧ X.2 = Y.2 * Z.2

variable {s : FreeMonoid A →* M}

def Parse.annotate {X : N} (p : G.Parse X) :
    (G.typed s).Parse (X, s (ofList p.yield)) :=
  match p with
  | .empty h => .empty ⟨h, map_one s⟩
  | .leaf h => .leaf ⟨h, rfl⟩
  | .unit (Y := Y) h q => .unit (Y := (Y, s (ofList q.yield))) ⟨h, rfl⟩ q.annotate
  | .fork (Y := Y) (Z := Z) h q r => .fork
      (Y := (Y, s (ofList q.yield))) (Z := (Z, s (ofList r.yield)))
      ⟨h, by simp only [Parse.yield, ofList_append, map_mul]⟩
      q.annotate r.annotate

@[simp] theorem Parse.annotate_yield {X : N} (p : G.Parse X) :
    (p.annotate (s := s)).yield = p.yield := by
  induction p <;> simp [Parse.annotate, Parse.yield, *]

def Parse.eraseTypes {X : N × M} (p : (G.typed s).Parse X) : G.Parse X.1 :=
  match p with
  | .empty h => .empty h.1
  | .leaf h => .leaf h.1
  | .unit h q => .unit h.1 q.eraseTypes
  | .fork h q r => .fork h.1 q.eraseTypes r.eraseTypes

@[simp] theorem Parse.eraseTypes_yield {X : N × M} (p : (G.typed s).Parse X) :
    p.eraseTypes.yield = p.yield := by
  induction p <;> simp [Parse.eraseTypes, Parse.yield, *]

theorem Parse.yield_type {X : N × M} (p : (G.typed s).Parse X) :
    s (ofList p.yield) = X.2 := by
  induction p with
  | empty h => exact (map_one s).trans h.2.symm
  | leaf h => exact h.2.symm
  | unit h _ ih => exact ih.trans h.2.symm
  | fork h _ _ ih₁ ih₂ =>
    simpa only [Parse.yield, ofList_append, map_mul, ih₁, ih₂] using h.2.symm

theorem typed_lang (G : NullableBinaryCFG N A) (s : FreeMonoid A →* M) :
    (G.typed s).lang = G.lang := by
  ext w
  constructor
  · rintro ⟨X, hX, p, rfl⟩
    exact ⟨X.1, hX, p.eraseTypes, by simp⟩
  · rintro ⟨X, hX, p, rfl⟩
    exact ⟨_, hX, p.annotate, by simp⟩

def Context.plug {H X : N} (c : G.Context H X) (p : G.Parse H) : G.Parse X :=
  match c with
  | .hole => p
  | .step (.unit h) d => .unit h (d.plug p)
  | .step (.left h q) d => .fork h (d.plug p) q
  | .step (.right h q) d => .fork h q (d.plug p)

def Context.comp {H X Y : N} (c : G.Context X Y) (d : G.Context H X) :
    G.Context H Y :=
  match c with
  | .hole => d
  | .step e c' => .step e (c'.comp d)

theorem Reach.child {X Y : N} (h : G.Reach X) (e : G.Edge X Y) : G.Reach Y := by
  obtain ⟨Z, hZ, ⟨c⟩⟩ := h
  exact ⟨Z, hZ, ⟨c.comp (.step e .hole)⟩⟩

theorem Reach.childContext {X H : N} (h : G.Reach X) (c : G.Context H X) : G.Reach H := by
  obtain ⟨Z, hZ, ⟨d⟩⟩ := h
  exact ⟨Z, hZ, ⟨d.comp c⟩⟩

def Context.exterior {H X : N} (c : G.Context H X) :
    FreeMonoid A × FreeMonoid A :=
  match c with
  | .hole => (1, 1)
  | .step (.unit _) d => d.exterior
  | .step (.left _ q) d => (d.exterior.1, d.exterior.2 * ofList q.yield)
  | .step (.right _ q) d => (ofList q.yield * d.exterior.1, d.exterior.2)

theorem Context.plug_yield {H X : N} (c : G.Context H X) (p : G.Parse H) :
    ofList (c.plug p).yield = c.exterior.1 * ofList p.yield * c.exterior.2 := by
  induction c with
  | hole => simp [Context.plug, Context.exterior]
  | step e d ih =>
    cases e <;> simp [Context.plug, Context.exterior, Parse.yield, ih, mul_assoc]

theorem Reach.same_distribution {X : N × M} (hX : (G.typed s).Reach X)
    (hS : WordSubst G.lang s) (p q : (G.typed s).Parse X) :
    WordDist G.lang (ofList p.yield) (ofList q.yield) := by
  obtain ⟨Y, hY, ⟨c⟩⟩ := hX
  have hplug (r : (G.typed s).Parse X) :
      c.exterior.1 * ofList r.yield * c.exterior.2 ∈ G.lang := by
    rw [← G.typed_lang s, ← c.plug_yield]
    exact ⟨Y, hY, c.plug r, rfl⟩
  exact hS (p.yield_type.trans q.yield_type.symm)
    ⟨c.exterior.1, c.exterior.2, hplug p, hplug q⟩

def Context.eraseTypes {H X : N × M} (c : (G.typed s).Context H X) :
    G.Context H.1 X.1 :=
  match c with
  | .hole => .hole
  | .step (.unit h) d => .step (.unit h.1) d.eraseTypes
  | .step (.left h p) d => .step (.left h.1 p.eraseTypes) d.eraseTypes
  | .step (.right h p) d => .step (.right h.1 p.eraseTypes) d.eraseTypes

theorem Reach.eraseTypes {X : N × M} (h : (G.typed s).Reach X) : G.Reach X.1 := by
  obtain ⟨Y, hY, ⟨c⟩⟩ := h
  exact ⟨Y.1, hY, ⟨c.eraseTypes⟩⟩

def Retained (G : NullableBinaryCFG N A) :=
  {X : N // Nonempty (G.Parse X) ∧ G.Reach X}

instance [Finite N] : Finite G.Retained := inferInstanceAs (Finite (Subtype _))

def retained (G : NullableBinaryCFG N A) : NullableBinaryCFG G.Retained A where
  initial := {X | X.val ∈ G.initial}
  empty X := G.empty X.val
  terminal X a := G.terminal X.val a
  single X Y := G.single X.val Y.val
  pair X Y Z := G.pair X.val Y.val Z.val

def Parse.retain {X : N} (p : G.Parse X) (h : G.Reach X) :
    G.retained.Parse ⟨X, ⟨⟨p⟩, h⟩⟩ :=
  match p with
  | .empty r => .empty r
  | .leaf r => .leaf r
  | .unit (Y := Y) r q => .unit (Y := ⟨Y, ⟨⟨q⟩, h.child (.unit r)⟩⟩) r
      (q.retain (h.child (.unit r)))
  | .fork (Y := Y) (Z := Z) r q t => .fork
      (Y := ⟨Y, ⟨⟨q⟩, h.child (.left r t)⟩⟩)
      (Z := ⟨Z, ⟨⟨t⟩, h.child (.right r q)⟩⟩) r (q.retain (h.child (.left r t)))
      (t.retain (h.child (.right r q)))

@[simp] theorem Parse.retain_yield {X : N} (p : G.Parse X) (h : G.Reach X) :
    (p.retain h).yield = p.yield := by
  induction p <;> simp [Parse.retain, Parse.yield, *]

def Parse.forgetRetained {X : G.Retained} (p : G.retained.Parse X) : G.Parse X.val :=
  match p with
  | .empty h => .empty h
  | .leaf h => .leaf h
  | .unit h q => .unit h q.forgetRetained
  | .fork h q r => .fork h q.forgetRetained r.forgetRetained

@[simp] theorem Parse.forgetRetained_yield {X : G.Retained} (p : G.retained.Parse X) :
    p.forgetRetained.yield = p.yield := by
  induction p <;> simp [Parse.forgetRetained, Parse.yield, *]

theorem retained_lang (G : NullableBinaryCFG N A) : G.retained.lang = G.lang := by
  ext w
  constructor
  · rintro ⟨X, hX, p, rfl⟩
    exact ⟨X.val, hX, p.forgetRetained, by simp⟩
  · rintro ⟨X, hX, p, rfl⟩
    exact ⟨_, hX, p.retain ⟨X, hX, ⟨.hole⟩⟩, by simp⟩

theorem retained_productive (X : G.Retained) : Nonempty (G.retained.Parse X) := by
  obtain ⟨p⟩ := X.property.1
  exact ⟨p.retain X.property.2⟩

/-- The weak graph already records rule and child position, but not a
sibling derivation. It is equivalent to reachability after pruning. -/
inductive Child (G : NullableBinaryCFG N A) : N → N → Type _ where
  | unit {X Y} : G.single X Y → Child G X Y
  | left {X Y Z} : G.pair X Y Z → Child G X Y
  | right {X Y Z} : G.pair X Y Z → Child G X Z

inductive Trail (G : NullableBinaryCFG N A) : N → Type _ where
  | root {X} : X ∈ G.initial → Trail G X
  | snoc {X Y} : Trail G X → Child G X Y → Trail G Y

theorem Context.retain_trail {H X : N} (c : G.Context H X) (p : G.Parse H)
    (hX : G.Reach X) (t : G.retained.Trail ⟨X, ⟨⟨c.plug p⟩, hX⟩⟩) :
    Nonempty (G.retained.Trail ⟨H, ⟨⟨p⟩, hX.childContext c⟩⟩) := by
  induction c with
  | hole => exact ⟨t⟩
  | step e c ih =>
    cases e with
    | unit h => exact ih (hX.child (.unit h)) (.snoc t (.unit h))
    | left h q =>
      let Z : G.Retained := ⟨_, ⟨⟨q⟩, hX.child (.right h (c.plug p))⟩⟩
      exact ih (hX.child (.left h q)) (.snoc t (.left (Z := Z) h))
    | right h q =>
      let Y : G.Retained := ⟨_, ⟨⟨q⟩, hX.child (.left h (c.plug p))⟩⟩
      exact ih (hX.child (.right h q)) (.snoc t (.right (Y := Y) h))

theorem retained_trail (X : G.Retained) : Nonempty (G.retained.Trail X) := by
  obtain ⟨p⟩ := X.property.1
  obtain ⟨Y, hY, ⟨c⟩⟩ := X.property.2
  exact c.retain_trail p ⟨Y, hY, ⟨.hole⟩⟩ (.root hY)

end P11.FixedTyping.NullableBinaryCFG
