import P13.WideForkLots
import P13.SiteSelection
import P13.PeriodCutWidths

/-! Choose a large common-label, common-phase group from a real
interval. Constancy of width refers to the literal original yields,
not to any requested replacement. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S]

private theorem widths_at_matching_labels {X : N} (p : Parse G X) {W : N} (outer : ParseContext G X W) (hW : W∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {J : ℕ} (u v : WideFork p J) (hLabel : u.label=v.label)
    (hLocU : pre.length≤u.start ∧ u.stop≤pre.length+R*a.val.length)
    (hLocV : pre.length≤v.start ∧ v.stop≤pre.length+R*a.val.length)
    (hStart : (u.start-pre.length)%a.val.length=(v.start-pre.length)%a.val.length)
    (hEnd : (u.stop-pre.length)%a.val.length=(v.stop-pre.length)%a.val.length) :
    u.width=v.width := by
  let i := u.start-pre.length
  let j := v.start-pre.length
  have hOffC : u.ctx.prefixWord.length=pre.length+i := by
    change u.start=pre.length+i
    dsimp only [i]
    omega
  have hOffD : v.ctx.prefixWord.length=pre.length+j := by
    change v.start=pre.length+j
    dsimp only [j]
    omega
  have hEndC : i+u.width=u.stop-pre.length := by dsimp only [i,WideFork.stop]; omega
  have hEndD : j+v.width=v.stop-pre.length := by dsimp only [j,WideFork.stop]; omega
  have hInsideC : i+u.focus.yield.length≤R*a.val.length := by change i+u.width≤_; omega
  have hInsideD : j+v.focus.yield.length≤R*a.val.length := by change j+v.width≤_; omega
  have hEnds : (i+u.focus.yield.length)%a.val.length=(j+v.focus.yield.length)%a.val.length := by
    change (i+u.width)%a.val.length=(j+v.width)%a.val.length
    rw [hEndC,hEndD,hEnd]
  have injection {Y Z : N} (C : ParseContext G Y X) (D : ParseContext G Z X)
      (u' : Parse G Y) (v' : Parse G Z) (hc : C.plug u'=p) (hd : D.plug v'=p) (hh : Y=Z)
      (hoC : C.prefixWord.length=pre.length+i) (hoD : D.prefixWord.length=pre.length+j)
      (hi : i+u'.yield.length≤R*a.val.length) (hj : j+v'.yield.length≤R*a.val.length)
      (hE : (i+u'.yield.length)%a.val.length=(j+v'.yield.length)%a.val.length) :
      u'.yield.length=v'.yield.length := by
    cases hh
    exact cut_width_eq p outer hW a s hSub idem hR pre post hWord C D u' v' hc hd i j hoC hoD
      hi hj hStart hE
  exact injection u.ctx v.ctx u.focus v.focus u.original v.original hLabel hOffC hOffD hInsideC hInsideD hEnds

/-- The largest key group is disjoint in word order. Retaining its
alternate entries gives a buffer of J letters and loses a factor
at most two in the exact node count. -/
theorem buffered_site_group [Fintype N] [DecidableEq N]
    {X : N} (p : Parse G X) {W : N} (outer : ParseContext G X W) (hW : W∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (l r J : ℕ) (T : ℕ) (short : ShortChoice G T) (hJ : 1<J)
    (hl : pre.length≤l) (hr : r≤pre.length+R*a.val.length) (hlr : l<r) :
    ∃ ys : List (WideFork p J), (∀ w∈ys, l≤w.start ∧ w.stop≤r) ∧
      (∀ u∈ys, ∀ v∈ys, u.label=v.label ∧ u.width=v.width ∧
        (u.start-pre.length)%a.val.length=(v.start-pre.length)%a.val.length ∧
        (u.stop-pre.length)%a.val.length=(v.stop-pre.length)%a.val.length) ∧
      ys.Pairwise (fun u v => u.stop+J≤v.start) ∧
      r-l < (2*Fintype.card N*a.val.length^2*ys.length+2*p.height+1)*J := by
  classical
  letI : Nonempty N := ⟨X⟩
  have ha : 0<a.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  letI : Nonempty (Fin a.val.length) := ⟨⟨0,ha⟩⟩
  have hrP : r≤p.yield.length := by
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    exact hr.trans (Nat.le_add_right _ _)
  obtain ⟨rows,hInside,hOrder,hCount⟩ := wide_forks_in_interval p short hJ hlr hrP
  let key (w : WideFork p J) : N × Fin a.val.length × Fin a.val.length :=
    ⟨w.label,⟨(w.start-pre.length)%a.val.length,Nat.mod_lt _ ha⟩,
      ⟨(w.stop-pre.length)%a.val.length,Nat.mod_lt _ ha⟩⟩
  obtain ⟨k,hK⟩ := largest_key_group key rows
  let xs := rows.filter (fun x => key x=k)
  let ys := alternate xs
  have hxSub : xs.Sublist rows := List.filter_sublist
  have hSub' : ys.Sublist rows := (alternate_sublist xs).trans hxSub
  have hEach (u : WideFork p J) (hu : u∈xs) :
      pre.length≤u.start ∧ u.stop≤pre.length+R*a.val.length := by
    have h := hInside u (hxSub.subset hu)
    exact ⟨hl.trans h.1,h.2.trans hr⟩
  have hSame (u : WideFork p J) (hu : u∈xs) (v : WideFork p J) (hv : v∈xs) :
      u.label=v.label ∧ u.width=v.width ∧
        (u.start-pre.length)%a.val.length=(v.start-pre.length)%a.val.length ∧
        (u.stop-pre.length)%a.val.length=(v.stop-pre.length)%a.val.length := by
    have hkey : key u=key v := (of_decide_eq_true (List.mem_filter.mp hu).2).trans (of_decide_eq_true (List.mem_filter.mp hv).2).symm
    have hlab := congrArg (fun x : N×Fin a.val.length×Fin a.val.length => x.1) hkey
    have hS := congrArg (fun x : N×Fin a.val.length×Fin a.val.length => x.2.1.val) hkey
    have hE := congrArg (fun x : N×Fin a.val.length×Fin a.val.length => x.2.2.val) hkey
    exact ⟨hlab,widths_at_matching_labels p outer hW a s hSub idem hR pre post hWord u v hlab
      (hEach u hu) (hEach v hv) hS hE,hS,hE⟩
  have hOrdered : xs.Pairwise (fun x y => x.stop≤y.start) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hs := List.pairwise_iff_getElem.mp (List.Pairwise.sublist hxSub hOrder) i j hi hj hij
    have he := (hSame _ (List.getElem_mem hi) _ (List.getElem_mem hj)).2.1
    rcases hs with hs | ⟨_,_,hlt⟩
    · exact hs
    · omega
  have hBuf : ys.Pairwise (fun u v => u.stop+J≤v.start) :=
    alternate_has_buffer xs WideFork.start WideFork.stop J hOrdered (fun u _ => by
      have h := u.wide
      unfold WideFork.stop WideFork.width
      omega)
  have hSize := (Nat.mul_le_mul_left (Fintype.card N*a.val.length^2) (alternate_count xs))
  have hRows : rows.length≤2*Fintype.card N*a.val.length^2*ys.length := by
    have hX : rows.length≤(Fintype.card N*a.val.length^2)*xs.length := by
      simpa only [xs,Fintype.card_prod,Fintype.card_fin,pow_two,Nat.mul_assoc] using hK
    exact hX.trans (by simpa only [ys,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hSize)
  refine ⟨ys,fun w hw => hInside w (hSub'.subset hw),?_,hBuf,hCount.trans_le ?_⟩
  · intro u hu v hv
    exact hSame u ((alternate_sublist xs).subset hu) v ((alternate_sublist xs).subset hv)
  · exact Nat.mul_le_mul_right _ (by omega)

end P13.OneHole
