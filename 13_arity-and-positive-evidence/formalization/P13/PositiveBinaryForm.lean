import P13.OriginalRuleThickness
import P11.CFGReachableTrim

/-! The stage-4 numbered binary normalization, with useless symbols
removed from the positive grammar rather than the nullable grammar.
This convention also permits no live label when no word is positive. -/
namespace P13.OriginalThickness
open P11.FixedTyping P11.FixedTyping.NullableBinaryCFG

namespace Live
open BinaryCFG

variable {N A : Type*} {H : BinaryCFG N A}

def Keep (H : BinaryCFG N A) (X : N) : Prop := H.Reach X ∧ Nonempty (H.Parse X)

abbrev Label (H : BinaryCFG N A) := {X // Keep H X}

def trim (H : BinaryCFG N A) : BinaryCFG (Label H) A where
  initial := {X | X.val∈H.initial}
  terminal X a := H.terminal X.val a
  single X Y := H.single X.val Y.val
  pair X Y Z := H.pair X.val Y.val Z.val

private def restrict {X : N}
    (p : H.Parse X) (h : H.Reach X) : (trim H).Parse ⟨X,⟨h,⟨p⟩⟩⟩ :=
  match p with
  | .leaf ha => .leaf ha
  | .unit (Y:=Y) hr u =>
      let hy := reach_child h (.unit hr .hole)
      .unit (Y:=⟨Y,⟨hy,⟨u⟩⟩⟩) hr (restrict u hy)
  | .fork (Y:=Y) (Z:=Z) hr u v =>
      let hy := reach_child h (.left hr .hole v)
      let hz := reach_child h (.right hr u .hole)
      .fork (Y:=⟨Y,⟨hy,⟨u⟩⟩⟩) (Z:=⟨Z,⟨hz,⟨v⟩⟩⟩) hr (restrict u hy) (restrict v hz)

private theorem restrict_yield {X : N} (p : H.Parse X) (h : H.Reach X) :
    (restrict p h).yield=p.yield := by
  induction p <;> simp [restrict,BinaryCFG.Parse.yield, *]

private def erase {X : Label H} : (trim H).Parse X→H.Parse X.val
  | .leaf h => .leaf h
  | .unit h p => .unit h (erase p)
  | .fork h p q => .fork h (erase p) (erase q)

private theorem erase_yield {X : Label H} (p : (trim H).Parse X) :
    (erase p).yield=p.yield := by
  induction p <;> simp [erase,BinaryCFG.Parse.yield, *]

private def restrict_context {X : N} (p : H.Parse X) :
    {Y : N} → (c : H.ParseContext X Y) → (h : H.Reach Y) → (trim H).ParseContext
      ⟨X,⟨reach_child h c,⟨p⟩⟩⟩ ⟨Y,⟨h,⟨c.plug p⟩⟩⟩
  | _, .hole, _ => .hole
  | _, .unit (Z:=Z) hr c, h =>
      let hz := reach_child h (.unit hr .hole)
      .unit (Z:=⟨Z,⟨hz,⟨c.plug p⟩⟩⟩) hr (restrict_context p c hz)
  | _, .left (Z:=Z) (V:=V) hr c r, h =>
      let hz := reach_child h (.left hr .hole r)
      let hv := reach_child h (.right hr (c.plug p) .hole)
      .left (Z:=⟨Z,⟨hz,⟨c.plug p⟩⟩⟩) (V:=⟨V,⟨hv,⟨r⟩⟩⟩) hr
        (restrict_context p c hz) (restrict r hv)
  | _, .right (Z:=Z) (V:=V) hr l c, h =>
      let hz := reach_child h (.left hr .hole (c.plug p))
      let hv := reach_child h (.right hr l .hole)
      .right (Z:=⟨Z,⟨hz,⟨l⟩⟩⟩) (V:=⟨V,⟨hv,⟨c.plug p⟩⟩⟩) hr
        (restrict l hz) (restrict_context p c hv)

theorem trim_language (H : BinaryCFG N A) : (trim H).lang=H.lang := by
  ext w
  constructor
  · rintro ⟨X,hX,p,rfl⟩
    exact ⟨X.val,hX,erase p,by simp [erase_yield]⟩
  · rintro ⟨X,hX,p,rfl⟩
    exact ⟨⟨X,⟨reach_initial hX,⟨p⟩⟩⟩,hX,restrict p (reach_initial hX),by simp [restrict_yield]⟩

theorem trim_live (X : Label H) : (trim H).Reach X ∧ Nonempty ((trim H).Parse X) := by
  obtain ⟨hr,⟨p⟩⟩ := X.2
  have hP : Nonempty ((trim H).Parse X) := ⟨restrict p hr⟩
  obtain ⟨Y,hY,⟨c⟩⟩ := hr
  exact ⟨⟨⟨Y,⟨reach_initial hY,⟨c.plug p⟩⟩⟩,hY,⟨restrict_context p c (reach_initial hY)⟩⟩,hP⟩

theorem occurs_in_positive_sentence (X : Label H) :
    ∃ Y ∈ (trim H).initial, ∃ c : (trim H).ParseContext X Y, ∃ p : (trim H).Parse X,
      FreeMonoid.ofList (c.plug p).yield ∈ (trim H).lang ∧ (c.plug p).yield≠[] := by
  obtain ⟨⟨Y,hY,⟨c⟩⟩,⟨p⟩⟩ := trim_live X
  exact ⟨Y,hY,c,p,(c.plug p).mem_lang hY,(c.plug p).yield_ne_nil⟩

theorem trim_short {T : ℕ} (h : H.HasShort T) (X : Label H) :
    ∃ p : (trim H).Parse X,p.yield.length≤T := by
  obtain ⟨q⟩ := X.property.2
  obtain ⟨p,hp⟩ := h q
  exact ⟨restrict p X.property.1,by simpa only [restrict_yield] using hp⟩

end Live

/-- The same counted grammar has linear label count, precisely the old
positive language, and an actual short productive occurrence for each
of its labels. A grammar whose positive language is empty contributes
no labels to the live presentation. -/
theorem positive_binary_form {N A : Type*} [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq A]
    (G : GeneralCFG N A) {T : ℕ} (h : RuleThickness G T) :
    let H := G.binary.retained.positive
    letI : Fintype G.binary.Retained := Fintype.ofFinite _
    letI : Fintype (Live.Label H) := Fintype.ofFinite _
    let B := Live.trim H
    B.lang=G.lang\{1} ∧ Fintype.card (Live.Label H)≤8*G.presentationSize ∧
      ∀ X : Live.Label H,B.Reach X ∧ ∃ p : B.Parse X,p.yield.length≤T := by
  dsimp only
  let H := G.binary.retained.positive
  letI : Fintype G.binary.Retained := Fintype.ofFinite _
  letI : Fintype (Live.Label H) := Fintype.ofFinite _
  have hN := (retained_table_counts G.binaryTable).1.trans G.binary_size_bound
  have hCards : Fintype.card (Live.Label H)≤Fintype.card G.binary.Retained :=
    Fintype.card_le_of_injective (fun x => x.val) Subtype.val_injective
  refine ⟨(Live.trim_language H).trans G.retained_positive_lang,hCards.trans hN,?_⟩
  intro X
  exact ⟨(Live.trim_live X).1,Live.trim_short (retained_positive_rule_thickness h) X⟩

end P13.OriginalThickness
