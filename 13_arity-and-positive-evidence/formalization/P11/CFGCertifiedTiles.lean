import P11.CFGPartBounds
import P11.CFGIndependentMarks

/-! An exact cover of a source yield by witnessed subderivations is
itself a replayable antichain. Piece boundaries and selectors refer
to source coordinates, even when replacements change length. -/

namespace P11.FixedTyping.BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A} {X : N}

namespace Mark

def replayAt (test : ℕ → Bool) : {X : N} → {p : Parse G X} → Mark G p → ℕ → Parse G X
  | _, _, .atRoot p q, i => if test i then q else p
  | _, _, .unit (h := h) m, i => .unit h (m.replayAt test i)
  | _, _, .left (h := h) (q := q) m, i => .fork h (m.replayAt test i) q
  | _, _, .right (h := h) (p := p) m, i => .fork h p (m.replayAt test (i+p.yield.length))
  | _, _, .both (h := h) (p := p) m n, i =>
    .fork h (m.replayAt test i) (n.replayAt test (i+p.yield.length))

theorem marked_length_le {p : Parse G X} (m : Mark G p) (i : ℕ) :
    (CutFrontier.spelling (m.locations i) false).length≤p.yield.length := by
  induction m generalizing i with
  | atRoot p q => simp [CutFrontier.spelling,locations,Slot.word,Swap.choose]
  | unit _ ih => exact ih i
  | left _ ih =>
    simpa only [locations,Parse.yield,List.length_append] using (ih i).trans (Nat.le_add_right _ _)
  | right _ ih =>
    simpa only [locations,Parse.yield,List.length_append] using (ih _).trans (Nat.le_add_left _ _)
  | both _ _ ih₁ ih₂ =>
    simpa only [locations,Parse.yield,CutFrontier.spelling,List.flatMap_append,List.length_append]
      using Nat.add_le_add (ih₁ i) (ih₂ _)

/-- If the marked words cover the old length, there is no unmarked
positive branch between them. In particular the output is exactly
the concatenation of the requested literal replacements. -/
theorem replayAt_full {p : Parse G X} (m : Mark G p) (test : ℕ → Bool) (i : ℕ)
    (hfull : (CutFrontier.spelling (m.locations i) false).length=p.yield.length) :
    (m.replayAt test i).yield=(m.locations i).flatMap (fun x => x.2.word (test x.1)) := by
  induction m generalizing i with
  | atRoot p q => cases he : test i <;> simp [replayAt,locations,Slot.word,Swap.choose,he]
  | unit _ ih => exact ih _ hfull
  | @left X Y Z h p q m ih =>
    have hlen := m.marked_length_le i
    have hpos : 0<q.yield.length := List.length_pos_iff.mpr q.yield_ne_nil
    simp only [locations,Parse.yield,List.length_append] at hfull
    omega
  | @right X Y Z h p q m ih =>
    have hlen := m.marked_length_le (i+p.yield.length)
    have hpos : 0<p.yield.length := List.length_pos_iff.mpr p.yield_ne_nil
    simp only [locations,Parse.yield,List.length_append] at hfull
    omega
  | @both X Y Z h p q m n ih₁ ih₂ =>
    have h₁ := m.marked_length_le i
    have h₂ := n.marked_length_le (i+p.yield.length)
    simp only [locations,Parse.yield,CutFrontier.spelling,List.flatMap_append,List.length_append] at hfull
    have he₁ : (CutFrontier.spelling (m.locations i) false).length=p.yield.length := by
      unfold CutFrontier.spelling at *; omega
    have he₂ : (CutFrontier.spelling (n.locations (i+p.yield.length)) false).length=q.yield.length := by
      unfold CutFrontier.spelling at *; omega
    simpa only [replayAt,Parse.yield,locations,List.flatMap_append] using
      congrArg₂ List.append (ih₁ i he₁) (ih₂ _ he₂)

end Mark

namespace CutFrontier

/-- A tile comes with the explicit same-source reaching context
needed to replace it along with tiles from other intervals. -/
def Witnessed (p : Parse G X) (base : ℕ) (x : Located G) : Prop :=
  ∃ c : ParseContext G x.2.1 X,
    c.plug x.2.2.before=p ∧ x.1=base+c.prefixWord.length

theorem Tiles.ordered {l r : ℕ} {xs : List (Located G)} (ht : Tiles l r xs) :
    xs.Pairwise (fun x y => x.1+x.width≤y.1) := by
  induction xs generalizing l with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_,ih ht.2⟩
    rw [ht.1]
    exact (ht.2.mem hy).1

theorem locations_witnessed {T : ℕ} (short : ShortChoice G T) (cuts : Finset ℕ)
    (p : Parse G X) (base : ℕ) :
    ∀ x ∈ locations short cuts p base, Witnessed p base x := by
  induction p generalizing base with
  | leaf h =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨.hole,rfl,by change base=base+0; omega⟩
  | unit h p ih =>
    intro x hx
    change x ∈ (if (interior cuts base p.yield.length).Nonempty then locations short cuts p base
      else [(base,⟨_,⟨Parse.unit h p,(short (Parse.unit h p)).val⟩⟩)]) at hx
    split at hx
    · obtain ⟨c,hp,hx⟩ := ih _ _ hx
      exact ⟨.unit h c,by simp [ParseContext.plug,hp],hx⟩
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨.hole,rfl,by change base=base+0; omega⟩
  | fork h p q ih₁ ih₂ =>
    intro x hx
    unfold locations at hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨c,he,hi⟩ := ih₁ _ _ hx
        exact ⟨.left h c q,by simp [ParseContext.plug,he],hi⟩
      · obtain ⟨c,he,hi⟩ := ih₂ _ _ hx
        exact ⟨.right h p c,by simp [ParseContext.plug,he],by
          simpa only [ParseContext.prefixWord,List.length_append,Nat.add_assoc] using hi⟩
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨.hole,rfl,by change base=base+0; omega⟩

/-- Replay an arbitrary full tiling of the original parse, even
if it was assembled by taking pieces from different frontiers. -/
theorem replay_witnessed_tiles (p : Parse G X) (base : ℕ) {xs : List (Located G)}
    (ht : Tiles base (base+p.yield.length) xs) (hw : ∀ x∈xs, Witnessed p base x)
    (test : ℕ → Bool) :
    ∃ q : Parse G X, q.yield=xs.flatMap (fun x => x.2.word (test x.1)) := by
  have hn : xs≠[] := by
    rintro rfl
    have hpos : 0<p.yield.length := List.length_pos_iff.mpr p.yield_ne_nil
    change base=base+p.yield.length at ht
    omega
  obtain ⟨m,hm⟩ := Mark.pack_ordered_locations base xs hn ht.ordered hw
  have hfull := ht.old_width
  have he : (spelling (m.locations base) false).length=p.yield.length := by rw [hm]; omega
  refine ⟨m.replayAt test base,?_⟩
  rw [m.replayAt_full test base he,hm]

end CutFrontier
end P11.FixedTyping.BinaryCFG
