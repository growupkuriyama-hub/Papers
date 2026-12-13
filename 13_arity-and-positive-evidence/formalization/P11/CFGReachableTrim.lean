import P11.CFGShortReaching

/-! Trim the positive binary grammar to labels with genuine reaching
contexts. A label need not have a parse to be retained, but every
productive retained label has a reaching context in the trimmed
grammar. All old yields at retained labels are preserved. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X Y Z : N}

namespace ParseContext

def compose : {Z : N} → ParseContext G Y Z → ParseContext G X Y → ParseContext G X Z
  | _, .hole, d => d
  | _, .unit h c, d => .unit h (compose c d)
  | _, .left h c p, d => .left h (compose c d) p
  | _, .right h p c, d => .right h p (compose c d)

end ParseContext

def Reach (G : BinaryCFG N A) (X : N) : Prop :=
  ∃ Y ∈ G.initial, Nonempty (ParseContext G X Y)

theorem reach_initial (h : X ∈ G.initial) : G.Reach X :=
  ⟨X,h,⟨.hole⟩⟩

theorem reach_child (h : G.Reach Y) (c : ParseContext G X Y) : G.Reach X := by
  obtain ⟨Z,hZ,⟨d⟩⟩ := h
  exact ⟨Z,hZ,⟨d.compose c⟩⟩

abbrev LiveLabel (G : BinaryCFG N A) := {X // G.Reach X}

def trimReach (G : BinaryCFG N A) : BinaryCFG (LiveLabel G) A where
  initial := {X | X.val ∈ G.initial}
  terminal X a := G.terminal X.val a
  single X Y := G.single X.val Y.val
  pair X Y Z := G.pair X.val Y.val Z.val

namespace Parse

def restrictReach : {X : N} → (p : Parse G X) → (h : G.Reach X) →
    (trimReach G).Parse ⟨X,h⟩
  | _, .leaf h, _ => .leaf h
  | _, .unit (Y:=Y) h p, hr =>
    let hy := reach_child hr (.unit h .hole)
    .unit (Y:=⟨Y,hy⟩) h (restrictReach p hy)
  | _, .fork (Y:=Y) (Z:=Z) h p q, hr =>
    let hy := reach_child hr (.left h .hole q)
    let hz := reach_child hr (.right h p .hole)
    .fork (Y:=⟨Y,hy⟩) (Z:=⟨Z,hz⟩) h (restrictReach p hy) (restrictReach q hz)

@[simp] theorem restrictReach_yield (p : Parse G X) (h : G.Reach X) :
    (p.restrictReach h).yield=p.yield := by
  induction p <;> simp [restrictReach,yield, *]

def eraseReach : {X : LiveLabel G} → (trimReach G).Parse X → Parse G X.val
  | _, .leaf h => .leaf h
  | _, .unit h p => .unit h p.eraseReach
  | _, .fork h p q => .fork h p.eraseReach q.eraseReach

@[simp] theorem eraseReach_yield {X : LiveLabel G} (p : (trimReach G).Parse X) :
    p.eraseReach.yield=p.yield := by
  induction p <;> simp [eraseReach,yield, *]

end Parse

/-- Restrict an actual context. For a sibling on the other side of
the hole, use the given positive focus derivation to witness its
reachability. -/
def ParseContext.restrictReach (p : Parse G X) :
    {Y : N} → (c : ParseContext G X Y) → (h : G.Reach Y) →
      ParseContext (trimReach G) ⟨X,reach_child h c⟩ ⟨Y,h⟩
  | _, .hole, _ => .hole
  | _, .unit (Z:=Z) h c, hr =>
    let hz := reach_child hr (.unit h .hole)
    .unit (Z:=⟨Z,hz⟩) h (restrictReach p c hz)
  | _, .left (Z:=Z) (V:=V) h c q, hr =>
    let hz := reach_child hr (.left h .hole q)
    let hv := reach_child hr (.right h (c.plug p) .hole)
    .left (Z:=⟨Z,hz⟩) (V:=⟨V,hv⟩) h (restrictReach p c hz) (q.restrictReach hv)
  | _, .right (Z:=Z) (V:=V) h q c, hr =>
    let hz := reach_child hr (.left h .hole (c.plug p))
    let hv := reach_child hr (.right h q .hole)
    .right (Z:=⟨Z,hz⟩) (V:=⟨V,hv⟩) h (q.restrictReach hz) (restrictReach p c hv)

theorem trimReach_lang (G : BinaryCFG N A) : (trimReach G).lang=G.lang := by
  ext w
  constructor
  · rintro ⟨X,hX,p,rfl⟩
    exact ⟨X.val,hX,p.eraseReach,by simp⟩
  · rintro ⟨X,hX,p,rfl⟩
    exact ⟨⟨X,reach_initial hX⟩,hX,p.restrictReach (reach_initial hX),by simp⟩

theorem trimReach_short {T : ℕ} (h : HasShort G T) : HasShort (trimReach G) T := by
  intro X p
  obtain ⟨q,hq⟩ := h p.eraseReach
  exact ⟨q.restrictReach X.property,by simpa using hq⟩

theorem trimReach_reachable (X : LiveLabel G) (h : Nonempty ((trimReach G).Parse X)) :
    (trimReach G).Reach X := by
  obtain ⟨p⟩ := h
  obtain ⟨Y,hY,⟨c⟩⟩ := X.property
  exact ⟨⟨Y,reach_initial hY⟩,hY,⟨c.restrictReach p.eraseReach (reach_initial hY)⟩⟩

end P11.FixedTyping.BinaryCFG
