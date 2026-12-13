import P13.CompletionGroupedTape

/-! Enumerate the touched runs once, from the original slot tape.
The enumeration is independent of the subtree reset selection.
Repeated block names are allowed and remain distinct positions. -/
namespace P13.Completion

open P11.FixedTyping P13.MCFG.TreeFrame
variable {A T : Type*} {d : ℕ}

structure TouchedRun (x : Tuple A d) where
  block : PosWord A
  extra : ℕ
  leading : ProtectedTape x (block.val^4)
  interior : Row A d
  interior_word : spelling x interior=block.val^(extra+1)
  trailing : ProtectedTape x block.val
  active : headIds interior≠[]

def PieceTape.selected {x : Tuple A d} {p : MarkedPiece A} : PieceTape x p → List (TouchedRun x)
  | .fixed _ => []
  | @PieceTape.run _ _ _ a e l mid he r =>
    if h : headIds mid=[] then [] else [⟨a,e,l,mid,he,r,h⟩]

def PiecesTape.selected {x : Tuple A d} :
    {ps : List (MarkedPiece A)} → PiecesTape x ps → List (TouchedRun x)
  | _, .nil => []
  | _, .cons p ps => p.selected++ps.selected

def SegmentsTape.selected {x : Tuple A d} :
    {ps : List (MarkedSegment A T)} → SegmentsTape x ps → List (TouchedRun x)
  | _, .nil => []
  | _, .letter _ ps => ps.selected
  | _, .slot p ps => p.selected++ps.selected

private theorem touchedCount_append (u v : List (Row A d)) :
    touchedCount (u++v)=touchedCount u+touchedCount v := by
  simp [touchedCount,List.filter_append]

theorem PieceTape.selected_count {x : Tuple A d} {p : MarkedPiece A} (P : PieceTape x p) :
    P.selected.length=touchedCount P.rows := by
  cases P with
  | fixed p =>
    simp [selected,rows,touchedCount,noComponent_iff_ids_nil.mp p.noHoles]
  | run l mid he r =>
    have hl := noComponent_iff_ids_nil.mp l.noHoles
    have hr := noComponent_iff_ids_nil.mp r.noHoles
    cases h : headIds mid <;> simp [selected,rows,touchedCount,hl,hr,h]

theorem PiecesTape.selected_count {x : Tuple A d} {ps : List (MarkedPiece A)} (P : PiecesTape x ps) :
    P.selected.length=touchedCount P.rows := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [selected,List.length_append,rows,touchedCount_append,p.selected_count,ih]

theorem SegmentsTape.selected_count {x : Tuple A d} {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) : P.selected.length=touchedCount P.rows := by
  induction P with
  | nil => rfl
  | letter p ps ih =>
    simpa only [selected,rows,touchedCount,List.filter_cons,noComponent_iff_ids_nil.mp p.noHoles,
      List.isEmpty_nil,Bool.not_true,if_false] using ih
  | slot p ps ih =>
    rw [selected,List.length_append,rows,touchedCount_append,p.selected_count,ih]

theorem SegmentsTape.selected_le {x : Tuple A d} {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) (once : ∀ i, holeCount i P.rows.flatten=1) :
    P.selected.length≤d :=
  P.selected_count ▸ touched_count_le P.rows once

private theorem untouched_empty_ids {rows : List (Row A d)} (h : touchedCount rows=0) :
    headIds rows.flatten=[] := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    have he : touchedCount (p::ps)=touchedCount [p]+touchedCount ps :=
      touchedCount_append [p] ps
    rw [h] at he
    have hp : headIds p=[] := by
      cases hh : headIds p with
      | nil => rfl
      | cons a l =>
        simp [touchedCount,hh] at he
        omega
    rw [List.flatten_cons,headIds_append,hp,ih (by omega)]
    rfl

theorem SegmentsTape.selected_pos {x : Tuple A d} {ps : List (MarkedSegment A T)}
    (P : SegmentsTape x ps) (pos : 0<d) (once : ∀ i, holeCount i P.rows.flatten=1) :
    0<P.selected.length := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he := untouched_empty_ids (P.selected_count.symm.trans hz)
  have hlen := length_headIds_eq P.rows.flatten
  rw [he] at hlen
  simp [once] at hlen
  omega

end P13.Completion
