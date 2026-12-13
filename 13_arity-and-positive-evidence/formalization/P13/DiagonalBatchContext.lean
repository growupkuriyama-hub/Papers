import P13.DiagonalBatchCode

/-! The short exterior for exchange condition (c), with the
virtual final site installed through its whole actual interval.
The guarded prefix of the interval is identified on both sides. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} [Fintype N] {G : BinaryCFG N A} {X Z : N} {p : Parse G X}

theorem BatchCode.short_context_before_virtual
    (a : PosWord A) (z : Word A) {pre post : List A} {R : ℕ}
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {b h d m : ℕ} (w : BatchCode p a pre b h d m z)
    (hOrd : b≤h) (hFit : h≤R)
    {q D : ℕ} (hAt : q=b+w.front) (hProtect : w.front≤2*D) (hD : 2*D≤q)
    (C : ParseContext G X Z) (hInit : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) :
    ∃ l r : Word A, l.length+r.length≤2*((2*p.height+1)*T)+Fintype.card N*T ∧
      l*a.val^(2*D)*z*r∈G.lang := by
  let left := pre.length+(q-2*D)*a.val.length
  let middle := pre.length+b*a.val.length
  let right := pre.length+h*a.val.length
  have hL : left≤middle := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hR : middle≤right := Nat.add_le_add_left (Nat.mul_le_mul_right _ hOrd) _
  have hEnd : right≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right a.val.length hFit) _).trans (Nat.le_add_right _ _)
  let old := ParseChange.unchanged p left middle
  have hOld : (DistChange.literal old).word=a.val^(2*D-w.front) := by
    have hs : q-2*D+(2*D-w.front)=b := by omega
    have hh := unchanged_aligned_power p pre a.val.toList post R (q-2*D) (2*D-w.front) hWord (by omega)
    rw [hs] at hh
    change FreeMonoid.ofList old.factor=_
    have hF : old.factor=powerWord a.val.toList (2*D-w.front) := hh
    rw [hF,powerWord_ofList,FreeMonoid.ofList_toList]
  let edit := (DistChange.literal old).append w.code hL hR
  have hShape : edit.word=a.val^(2*D)*z := by
    rw [DistChange.append_word,hOld,w.shape,←mul_assoc,←pow_add,Nat.sub_add_cancel hProtect]
  obtain ⟨l,r,hE,hv⟩ := edit.short_context (hL.trans hR) hEnd C hInit short
  rw [hShape] at hv
  exact ⟨l,r,hE,by simpa only [mul_assoc] using hv⟩

end P13.OneHole
