import P11.CFGTwoMaskReplay

/-! Literal replay at original offsets. The cursor is never shifted
by a replacement's length: all gaps are read from the unchanged
source word. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A}

def renderLocated (source : List A) (pick : ℕ→Bool) :
    List (Located G) → ℕ → ℕ → List A
  | [], cursor, _ => source.drop cursor
  | v::vs, cursor, i =>
    (source.drop cursor).take (v.1-cursor) ++ v.2.word (pick i) ++
      renderLocated source pick vs (v.1+v.width) (i+1)

private theorem drop_cursor {source pre : List A} {cursor : ℕ}
    (hp : cursor=pre.length) (tail : List A) (he : source=pre++tail) :
    source.drop cursor=tail := by rw [he,hp,List.drop_left]

private theorem render_body (frames : List (Layout.Frame G)) (back : List (Slot G))
    (source : List A) (cursor i : ℕ) (pick : ℕ→Bool)
    (he : source.drop cursor=(Layout.seedBody (fun _ => false) frames i)++Layout.oldGap back) :
    renderLocated source pick (Layout.bodyPositions frames cursor) cursor i =
      Layout.mixedBody (fun _ => false) pick frames i++Layout.oldGap back := by
  induction frames generalizing cursor i with
  | nil => exact he
  | cons v vs ih =>
    let gap := Layout.oldGap v.1
    let slot := v.2
    let next := cursor+gap.length+Layout.SlotWidth slot
    have hE : source.drop cursor=gap++slot.word false++(Layout.seedBody (fun _ => false) vs (i+1)++Layout.oldGap back) := by
      simpa only [Layout.seedBody,List.append_assoc] using he
    have hg : (source.drop cursor).take ((cursor+gap.length)-cursor)=gap := by
      rw [hE,Nat.add_sub_cancel_left,List.append_assoc,List.take_left]
    have hTail : source.drop next=Layout.seedBody (fun _ => false) vs (i+1)++Layout.oldGap back := by
      have hh := congrArg (List.drop (gap++slot.word false).length) hE
      rw [List.drop_left,List.drop_drop,List.length_append] at hh
      rw [Layout.word_false_length] at hh
      simpa only [next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    change (source.drop cursor).take ((cursor+gap.length)-cursor)++slot.word (pick i)++
      renderLocated source pick (Layout.bodyPositions vs next) next (i+1) =
      Layout.mixedBody (fun _ => false) pick (v::vs) i++Layout.oldGap back
    rw [hg,ih next (i+1) hTail]
    simp only [Layout.mixedBody,List.append_assoc]
    rfl

/-- A layout with unchanged gaps is exactly simultaneous literal
replacement at its actual original positions and old widths. -/
theorem render_layout (w : Layout G) (pick : ℕ→Bool) :
    renderLocated (w.seedWord (fun _ => false) 0) pick (w.locations 0) 0 0 =
      w.mixedWord (fun _ => false) pick 0 := by
  let source := w.seedWord (fun _ => false) 0
  let front := Layout.oldGap w.front
  let cursor := front.length+Layout.SlotWidth w.first
  have hS : source=front++w.first.word false++(Layout.seedBody (fun _ => false) w.middle 1++Layout.oldGap w.back) := by
    simp only [source,Layout.seedWord,front,List.append_assoc]
  have hFront : source.take front.length=front := by rw [hS,List.append_assoc,List.take_left]
  have hTail : source.drop cursor=Layout.seedBody (fun _ => false) w.middle 1++Layout.oldGap w.back := by
    have he : cursor=(front++w.first.word false).length := by rw [List.length_append,Layout.word_false_length]
    exact drop_cursor he _ hS
  simp only [Layout.locations,renderLocated,Nat.zero_add,Nat.sub_zero,List.drop_zero]
  change source.take front.length++w.first.word (pick 0)++
    renderLocated source pick (Layout.bodyPositions w.middle cursor) cursor 1 =_
  rw [hFront,render_body _ _ _ _ _ _ hTail]
  simp only [Layout.mixedWord,List.append_assoc]
  rfl

end P13.OneHole
