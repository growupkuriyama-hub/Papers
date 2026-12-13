import P11.CFGInterchangeCut

/-! The actual grafting cut for Paper 13 uses the balanced cut
already available for an arbitrary number of marked positions.
For four marks, more than one third and at most two thirds means
exactly two marks. -/
namespace P13.Crossing
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A}

theorem four_mark_cut {X : N} (p : Parse G X) (marks : Finset ℕ)
    (hFour : marks.card=4) (hIn : ∀ i∈marks, i<p.yield.length) :
    ∃ (Y : N) (q : Parse G Y) (C : ParseContext G Y X), C.plug q=p ∧
      p.yield=C.prefixWord++q.yield++C.suffixWord ∧
      (intervalMarks marks C.prefixWord.length q.yield.length).card=2 := by
  obtain ⟨Y,q,C,hPlug,hWord,hLower,hUpper⟩ := Parse.balanced_interchange_cut marks p (by omega) hIn
  exact ⟨Y,q,C,hPlug,hWord,by omega⟩


/-- Counting reduces to injectivity of the actual crossing records.
The partner index is held constant; recording the whole pair would
give a quadratic rather than a linear number of choices. -/
theorem bound_from_crossing_records [Fintype N] {m Λ : ℕ}
    (record : Fin m × Fin m → Fin 3 × N × Fin (Λ+1) × Fin (Λ+1) × Fin m)
    (hinj : Function.Injective record) : m≤3*Fintype.card N*(Λ+1)^2 := by
  have h := Fintype.card_le_of_injective record hinj
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  by_cases hm : 0<m
  · have h' : m*m≤(3*Fintype.card N*(Λ+1)^2)*m := by
      simpa only [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
    exact Nat.le_of_mul_le_mul_right h' hm
  · omega

end P13.Crossing
