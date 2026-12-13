import P11.AlignedOutsideFibres
import P11.AlignedBlockCells

/-! Lift a short distribution representative from an aligned slice
to the original word context. Literal ends are restored, and type
equality is transported before applying raw substitutability. -/

namespace P11.FixedTyping.AlignedBlocks

open FreeMonoid BinaryCFG

variable {N A S : Type*} [Semigroup S] {G : BinaryCFG N A}

theorem extend_sliceTyping {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S)
    (w : FreeMonoid (Block A D)) :
    extendTyping (sliceTyping s hD) w = extendTyping s (expandHom A D w) := by
  by_cases hw : w=1
  · simp [hw]
  · let p : PosWord (Block A D) := ⟨w,hw⟩
    let q : PosWord A := ⟨expandHom A D w,fun h => hw (expandHom_injective hD (h.trans (map_one _).symm))⟩
    change extendTyping (sliceTyping s hD) p.val = extendTyping s q.val
    rw [extendTyping_pos,extendTyping_pos]
    rfl

/-- Any aligned central operand can be spelled with a literal prefix
and suffix of length less than the width, even if the literal suffix
overlaps the original operand's unaligned remainder. -/
theorem aligned_context_ends {D : ℕ} (hD : 0<D) (left middle right : List A)
    (hmid : D ∣ middle.length) :
    ∃ pre tail : List A, ∃ l v r : List (Block A D),
      pre.length<D ∧ tail.length<D ∧
      left=pre++expand l ∧ middle=expand v ∧ right=expand r++tail := by
  let p := left.length%D
  let n := right.length-right.length%D
  have hp : p≤left.length := Nat.mod_le ..
  have hn : n≤right.length := Nat.sub_le ..
  have hl : D ∣ (left.drop p).length := by
    simp only [List.length_drop,p]
    exact ⟨left.length/D,by have h := Nat.mod_add_div left.length D; omega⟩
  have hr : D ∣ (right.take n).length := by
    simp only [List.length_take,Nat.min_eq_left hn,n]
    exact ⟨right.length/D,by have h := Nat.mod_add_div right.length D; omega⟩
  obtain ⟨l,hl⟩ := exists_blocks_of_dvd hl
  obtain ⟨v,hv⟩ := exists_blocks_of_dvd hmid
  obtain ⟨r,hr⟩ := exists_blocks_of_dvd hr
  refine ⟨left.take p,right.drop n,l,v,r,?_,?_,?_,hv.symm,?_⟩
  · simp only [List.length_take,Nat.min_eq_left hp,p]
    exact Nat.mod_lt _ hD
  · simp only [List.length_drop,n]
    have h := Nat.mod_lt right.length hD
    have h' := Nat.mod_le right.length D
    omega
  · rw [hl,List.take_append_drop]
  · rw [hr,List.take_append_drop]

/-- Restore the original literal remainder of an operand. The same
old full context accepts both candidates, so the result is a raw
distribution representative, not merely a same-type short word. -/
theorem slice_to_raw_distribution {D : ℕ} (hD : 0<D) (s : PosWord A →ₙ* S)
    (hsub : PositiveWordSubst G.lang s) (pre tail : List A)
    (l r old short : FreeMonoid (Block A D)) (rem right : FreeMonoid A)
    (hold : old≠1) (hshort : short≠1)
    (hRight : expandHom A D r*ofList tail=rem*right)
    (haccept : (ofList pre*expandHom A D l)*(expandHom A D old*rem)*right ∈ G.lang)
    (hDist : WordDist (sliceGrammar G D pre tail).lang old short)
    (hType : extendTyping (sliceTyping s hD) old=extendTyping (sliceTyping s hD) short) :
    WordDist G.lang (expandHom A D old*rem) (expandHom A D short*rem) := by
  let ex := expandHom A D
  have hne {w : FreeMonoid (Block A D)} (hw : w≠1) : (l*w*r).toList≠[] := by
    intro hh
    have hh' := congrArg List.length hh
    change (l*w*r).length=0 at hh'
    simp only [length_mul] at hh'
    exact hw (length_eq_zero.mp (by omega))
  have in_slice {w : FreeMonoid (Block A D)} (hw : w≠1) :
      l*w*r ∈ (sliceGrammar G D pre tail).lang ↔
        (ofList pre*ex l)*(ex w*rem)*right ∈ G.lang := by
    have he := slice_language (pre:=pre) (tail:=tail) G hD (l*w*r).toList
    rw [ofList_toList,and_iff_right (hne hw)] at he
    have hraw : ofList (pre++expand (l*w*r).toList++tail) =
        (ofList pre*ex l)*(ex w*rem)*right := by
      rw [ofList_append,ofList_append]
      change ofList pre*ex (l*w*r)*ofList tail = _
      simp only [map_mul,mul_assoc]
      have hr : ex r*ofList tail=rem*right := hRight
      rw [hr]
    rwa [hraw] at he
  have hnew := (in_slice hshort).mp ((hDist l r).mp ((in_slice hold).mpr haccept))
  apply wordSubst_extendTyping hsub
  · simp only [map_mul]
    rw [← extend_sliceTyping hD s old,← extend_sliceTyping hD s short,hType]
  · exact ⟨ofList pre*ex l,right,haccept,hnew⟩

end P11.FixedTyping.AlignedBlocks
