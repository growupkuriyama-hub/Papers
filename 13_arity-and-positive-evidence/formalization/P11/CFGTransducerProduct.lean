import P11.CFGMarkCompile
import Mathlib.Data.Fintype.Prod

/-! Positive binary grammar for an image under a letter transducer.
A transition consumes one input letter and emits at most one output
letter. Nonempty cell languages are represented exactly: both the
proof of soundness and the proof of completeness retain the raw
derivation and its entry/exit states. -/

namespace P11.FixedTyping

structure LetterTransducer (Q A B : Type*) where
  step : Q → A → Option B → Q → Prop
  initial : Set Q
  final : Set Q

namespace LetterTransducer

variable {Q A B N : Type*} {F : LetterTransducer Q A B}
variable {G : BinaryCFG N A}

def emit (b : Option B) (tail : List B) : List B := b.elim tail (· :: tail)

@[simp] theorem emit_append (b : Option B) (xs ys : List B) :
    emit b xs ++ ys = emit b (xs ++ ys) := by cases b <;> rfl

inductive Run (F : LetterTransducer Q A B) : Q → List A → List B → Q → Prop
  | nil (s : Q) : Run F s [] [] s
  | cons {s m t a o xs ys} : F.step s a o m → Run F m xs ys t →
      Run F s (a::xs) (emit o ys) t

namespace Run

theorem append {s m t : Q} {xs zs : List A} {ys ws : List B}
    (h₁ : F.Run s xs ys m) (h₂ : F.Run m zs ws t) :
    F.Run s (xs ++ zs) (ys ++ ws) t := by
  induction h₁ with
  | nil => exact h₂
  | cons step _ ih => simpa only [List.cons_append,emit_append] using Run.cons step (ih h₂)

theorem split {s t : Q} (xs zs : List A) {out : List B}
    (h : F.Run s (xs ++ zs) out t) :
    ∃ m ys ws, out = ys ++ ws ∧ F.Run s xs ys m ∧ F.Run m zs ws t := by
  induction xs generalizing s out with
  | nil => exact ⟨s,[],out,rfl,.nil s,h⟩
  | cons a xs ih =>
    change F.Run s (a :: (xs ++ zs)) out t at h
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨m,ys,ws,rfl,ha,hb⟩ := ih h₂
      exact ⟨m,emit _ ys,ws,(emit_append _ ys ws).symm,.cons h₁ ha,hb⟩

theorem output_le_input {s t : Q} {xs : List A} {ys : List B}
    (h : F.Run s xs ys t) : ys.length ≤ xs.length := by
  induction h with
  | nil => simp
  | @cons s m t a o xs ys _ _ ih =>
    cases o <;> simp [emit] <;> omega

end Run

abbrev Cell (N Q : Type*) := N × Q × Q

namespace Product

def Output (G : BinaryCFG N A) (F : LetterTransducer Q A B)
    (c : Cell N Q) (w : List B) : Prop :=
  ∃ p : G.Parse c.1, F.Run c.2.1 p.yield w c.2.2

def Drops (G : BinaryCFG N A) (F : LetterTransducer Q A B) (c : Cell N Q) : Prop :=
  Output G F c []

/-- An output-silent child of a raw binary rule becomes a unit
option with the *correct* intermediate state. It is not simply dropped
without a nullability proof. -/
inductive Single (G : BinaryCFG N A) (F : LetterTransducer Q A B) :
    Cell N Q → Cell N Q → Prop
  | raw {X Y s t} : G.single X Y → Single G F (X,s,t) (Y,s,t)
  | keepLeft {X Y Z s m t} : G.pair X Y Z → Drops G F (Z,m,t) →
      Single G F (X,s,t) (Y,s,m)
  | keepRight {X Y Z s m t} : G.pair X Y Z → Drops G F (Y,s,m) →
      Single G F (X,s,t) (Z,m,t)

inductive Pair (G : BinaryCFG N A) (Q : Type*) : Cell N Q → Cell N Q → Cell N Q → Prop
  | raw {X Y Z : N} {s m t : Q} : G.pair X Y Z → Pair G Q (X,s,t) (Y,s,m) (Z,m,t)

def grammar (G : BinaryCFG N A) (F : LetterTransducer Q A B) : BinaryCFG (Cell N Q) B where
  initial := { c | c.1 ∈ G.initial ∧ c.2.1 ∈ F.initial ∧ c.2.2 ∈ F.final }
  terminal c b := ∃ a, G.terminal c.1 a ∧ F.step c.2.1 a (some b) c.2.2
  single := Single G F
  pair := Pair G Q

theorem parse_sound {c : Cell N Q} (p : (grammar G F).Parse c) :
    Output G F c p.yield := by
  induction p with
  | leaf h =>
    obtain ⟨a,ha,hs⟩ := h
    exact ⟨.leaf ha,.cons hs (.nil _)⟩
  | unit h q ih =>
    obtain ⟨u,hu⟩ := ih
    cases h with
    | raw hr => exact ⟨.unit hr u,hu⟩
    | keepLeft hr hz =>
      obtain ⟨v,hv⟩ := hz
      exact ⟨.fork hr u v,by simpa using hu.append hv⟩
    | keepRight hr hy =>
      obtain ⟨v,hv⟩ := hy
      exact ⟨.fork hr v u,by simpa using hv.append hu⟩
  | fork h p q ihp ihq =>
    obtain ⟨u,hu⟩ := ihp
    obtain ⟨v,hv⟩ := ihq
    cases h with
    | raw hr => exact ⟨.fork hr u v,hu.append hv⟩

theorem parse_complete {X : N} (p : G.Parse X) {s t : Q} {out : List B}
    (run : F.Run s p.yield out t) (hn : out ≠ []) :
    ∃ q : (grammar G F).Parse (X,s,t), q.yield=out := by
  induction p generalizing s t out with
  | @leaf X a ha =>
    change F.Run s [a] out t at run
    cases run with
    | @cons _ m _ _ o _ ys hs ht =>
      cases ht
      cases o with
      | none => exact (hn rfl).elim
      | some b => exact ⟨.leaf ⟨a,ha,hs⟩,rfl⟩
  | unit hr p ih =>
    obtain ⟨q,hq⟩ := ih run hn
    exact ⟨.unit (.raw hr) q,hq⟩
  | fork hr p q ihp ihq =>
    obtain ⟨m,ys,ws,rfl,hp,hq⟩ := (Run.split p.yield q.yield run)
    by_cases hys : ys=[]
    · subst ys
      have hw : ws ≠ [] := by simpa using hn
      obtain ⟨v,hv⟩ := ihq hq hw
      exact ⟨.unit (.keepRight hr ⟨p,hp⟩) v,hv⟩
    · obtain ⟨u,hu⟩ := ihp hp hys
      by_cases hws : ws=[]
      · subst ws
        exact ⟨.unit (.keepLeft hr ⟨q,hq⟩) u,by simpa using hu⟩
      · obtain ⟨v,hv⟩ := ihq hq hws
        exact ⟨.fork (.raw hr) u v,by simp [BinaryCFG.Parse.yield,hu,hv]⟩

theorem nonempty_output_iff {c : Cell N Q} (out : List B) :
    (∃ p : (grammar G F).Parse c, p.yield=out) ↔ out ≠ [] ∧ Output G F c out := by
  obtain ⟨X,s,t⟩ := c
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.yield_ne_nil,parse_sound p⟩
  · rintro ⟨hn,p,hp⟩
    exact parse_complete p hp hn

theorem lang_iff (out : List B) :
    FreeMonoid.ofList out ∈ (grammar G F).lang ↔ out ≠ [] ∧
      ∃ X ∈ G.initial, ∃ s ∈ F.initial, ∃ t ∈ F.final, Output G F (X,s,t) out := by
  constructor
  · rintro ⟨⟨X,s,t⟩,⟨hX,hs,ht⟩,p,hp⟩
    have he := FreeMonoid.ofList.injective hp
    obtain ⟨hn,h⟩ := (nonempty_output_iff out).mp ⟨p,he⟩
    exact ⟨hn,X,hX,s,hs,t,ht,h⟩
  · rintro ⟨hn,X,hX,s,hs,t,ht,h⟩
    obtain ⟨p,hp⟩ := (nonempty_output_iff out).mpr ⟨hn,h⟩
    exact ⟨(X,s,t),⟨hX,hs,ht⟩,p,congrArg FreeMonoid.ofList hp⟩

/-- The product carries one entry and one exit state per old label. -/
theorem card_cells [Fintype N] [Fintype Q] :
    Fintype.card (Cell N Q) = Fintype.card N * Fintype.card Q ^ 2 := by
  simp [Cell,pow_two]

/-- It suffices to bound the shortest input for every productive
nonempty-output cell; no type condition is imposed on that witness. -/
theorem hasShort_of_cell_input_bound {T : ℕ}
    (h : ∀ c : Cell N Q, (∃ out, out ≠ [] ∧ Output G F c out) →
      ∃ (p : G.Parse c.1) (out : List B), out ≠ [] ∧ F.Run c.2.1 p.yield out c.2.2 ∧ p.yield.length≤T) :
    BinaryCFG.HasShort (grammar G F) T := by
  intro c p
  obtain ⟨u,out,hn,hr,hT⟩ := h c ⟨p.yield,p.yield_ne_nil,parse_sound p⟩
  obtain ⟨q,hq⟩ := (nonempty_output_iff out).mpr ⟨hn,u,hr⟩
  exact ⟨q,hq ▸ (hr.output_le_input.trans hT)⟩

end Product
end LetterTransducer
end P11.FixedTyping
