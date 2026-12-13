import P13.PeriodDeletion
import P13.CrossingAlignment

/-! Same-phase branch occurrences in a short-period cutoff cannot
have different widths. This uses the two actual reaching contexts. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A}

/-- Recover the literal left, inside and right of a real cut inside
a power. Exterior material is kept separate from the power. -/
theorem cut_in_power {X Y : N} (C : ParseContext G Y X) (p : Parse G Y)
    (pre post a : List A) {R i : ℕ}
    (he : (C.plug p).yield=pre++powerWord a R++post)
    (hOff : C.prefixWord.length=pre.length+i)
    (hEnd : i+p.yield.length≤R*a.length) :
    C.prefixWord=pre++(powerWord a R).take i ∧
    p.yield=slice (powerWord a R) i p.yield.length ∧
    C.suffixWord=(powerWord a R).drop (i+p.yield.length)++post := by
  let W := powerWord a R
  have hi : i≤W.length := by rw [powerWord_length]; omega
  have ht : (W.take i).length=i := by rw [List.length_take,Nat.min_eq_left hi]
  have hd : (W.drop i).length=W.length-i := List.length_drop
  have hE : C.prefixWord++p.yield++C.suffixWord=pre++W.take i++[]++W.drop i++post := by
    rw [←C.plug_yield,he]
    change pre++W++post=_
    calc
      _ = pre++(W.take i++W.drop i)++post := by rw [List.take_append_drop]
      _ = _ := by simp only [List.append_nil,List.append_assoc]
  have hw : i+p.yield.length≤W.length := by rw [powerWord_length]; exact hEnd
  have hDrop : (W.take i).drop i=[] := List.drop_eq_nil_of_le ht.le
  have h := P13.Crossing.split_by_neighbors pre (W.take i) [] (W.drop i) post
    C.prefixWord p.yield C.suffixWord hE (by omega) (by omega) (by simp only [List.length_nil]; omega)
    (by simp only [List.length_nil,Nat.add_zero,ht,hd]; omega)
  simpa only [hOff,ht,Nat.add_sub_cancel_left,List.length_nil,Nat.add_zero,Nat.add_sub_add_left,
    List.take_take,Nat.min_self,hDrop,List.nil_append,List.drop_drop, slice] using h

variable {S : Type*} [Semigroup S]

theorem cut_width_le {X Y : N} (p : Parse G X) {W : N} (outer : ParseContext G X W) (hW : W∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (C D : ParseContext G Y X) (u v : Parse G Y)
    (hC : C.plug u=p) (hD : D.plug v=p) (i j : ℕ)
    (hOffC : C.prefixWord.length=pre.length+i) (hOffD : D.prefixWord.length=pre.length+j)
    (hSpanC : i+u.yield.length≤R*a.val.length) (hSpanD : j+v.yield.length≤R*a.val.length)
    (hPhase : i%a.val.length=j%a.val.length)
    (hEnds : (i+u.yield.length)%a.val.length=(j+v.yield.length)%a.val.length) :
    u.yield.length≤v.yield.length := by
  have hwC : (C.plug u).yield=pre++powerWord a.val.toList R++post := by rw [hC,hWord]
  obtain ⟨hL,_,hR'⟩ := cut_in_power C u pre post a.val.toList hwC hOffC hSpanC
  have hwD : (D.plug v).yield=pre++powerWord a.val.toList R++post := by rw [hD,hWord]
  obtain ⟨_,hV,_⟩ := cut_in_power D v pre post a.val.toList hwD hOffD hSpanD
  have ho := outer.plug_mem_lang hW p
  rw [hWord,FreeMonoid.ofList_append,FreeMonoid.ofList_append,powerWord_ofList,FreeMonoid.ofList_toList] at ho
  have hv : 0<v.yield.length := List.length_pos_iff.mpr v.yield_ne_nil
  apply width_le_of_period_graft s a hSub idem hR hv hSpanC hSpanD hPhase hEnds
    (FreeMonoid.ofList (outer.prefixWord++pre)) (FreeMonoid.ofList (post++outer.suffixWord))
  · simpa only [FreeMonoid.ofList_append,mul_assoc] using ho
  · have hg := outer.plug_mem_lang hW (C.plug v)
    rw [C.plug_yield,hL,hV,hR'] at hg
    simpa only [FreeMonoid.ofList_append,mul_assoc] using hg


/-- Two occurrences of the same label and two boundary phases in
the original power have the same width. The legal graft is used
in both directions. -/
theorem cut_width_eq {X Y : N} (p : Parse G X) {W : N} (outer : ParseContext G X W) (hW : W∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (C D : ParseContext G Y X) (u v : Parse G Y)
    (hC : C.plug u=p) (hD : D.plug v=p) (i j : ℕ)
    (hOffC : C.prefixWord.length=pre.length+i) (hOffD : D.prefixWord.length=pre.length+j)
    (hSpanC : i+u.yield.length≤R*a.val.length) (hSpanD : j+v.yield.length≤R*a.val.length)
    (hPhase : i%a.val.length=j%a.val.length)
    (hEnds : (i+u.yield.length)%a.val.length=(j+v.yield.length)%a.val.length) :
    u.yield.length=v.yield.length :=
  le_antisymm
    (cut_width_le p outer hW a s hSub idem hR pre post hWord C D u v hC hD i j
      hOffC hOffD hSpanC hSpanD hPhase hEnds)
    (cut_width_le p outer hW a s hSub idem hR pre post hWord D C v u hD hC j i
      hOffD hOffC hSpanD hSpanC hPhase.symm hEnds.symm)

end P13.OneHole
