import P13.CompletionRunBoundaries

open P13 P13.Completion P11.FixedTyping

private def a : PosWord Char := ⟨FreeMonoid.ofList ['a','b'],
  fun h => List.cons_ne_nil 'a' ['b'] (FreeMonoid.ofList.injective h)⟩

private def parts : List (MarkedSegment Char Bool) :=
  [.slot {true} [.fixed 1,.run a 0,.fixed 1],.literal '#',
    .slot {false} [.fixed (FreeMonoid.of 'c')]]

private def ps := parts.flatMap MarkedSegment.pieces

example : Guarded ps := expanded_guarded _
example : ProtectedAt ps 7 := by
  exact .inr ⟨by decide,.inl ⟨rfl,by decide⟩⟩
example : ¬ProtectedAt ps 8 := by
  simp only [ps,parts,MarkedSegment.pieces,List.flatMap_cons,List.flatMap_nil,
    MarkedPiece.pieces,List.cons_append,List.nil_append,ProtectedAt,
    Bool.false_eq_true,Bool.true_eq_false,FreeMonoid.length_one,
    Nat.sub_zero,not_false_eq_true,false_and,or_false,false_or]
  decide
example : ProtectedAt ps 10 :=
  .inr ⟨by decide,.inr ⟨by decide,.inr ⟨by decide,.inl ⟨rfl,by decide⟩⟩⟩⟩

example : (markSet ps).card=12 := by decide
example : 8∉markSet ps := by decide
