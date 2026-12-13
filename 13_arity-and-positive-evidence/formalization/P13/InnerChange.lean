import P13.InnerGraft

/-! Restrict a whole window change, including its exact changed
factor, to an actual occurrence containing its strict left cut. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod CutFrontier

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N}

private def shiftLoc (k : ℕ) (x : Located G) : Located G :=
  (x.1-k,x.2)

private theorem render_remove_prefix (pre w : List A) (xs : List (Located G)) (c i : ℕ)
    (hc : pre.length≤c) (hxs : ∀ x∈xs, pre.length≤x.1) :
    renderEdits (pre++w) (fun _ => true) (xs.map locatedEdit) c i =
      renderEdits w (fun _ => true) ((xs.map (shiftLoc pre.length)).map locatedEdit)
        (c-pre.length) i := by
  induction xs generalizing c i with
  | nil =>
    simp only [List.map_nil,renderEdits]
    rw [List.drop_append_eq_append_drop, List.drop_eq_nil_of_le hc,List.nil_append]
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have hEnd : pre.length≤x.1+x.width := hx.trans (Nat.le_add_right _ _)
    have hD : (pre++w).drop c=w.drop (c-pre.length) := by
      rw [List.drop_append_eq_append_drop,List.drop_eq_nil_of_le hc,List.nil_append]
    simp only [List.map_cons,renderEdits,locatedEdit,slice,shiftLoc,hD]
    rw [show x.1-pre.length+Located.width (x.1-pre.length,x.2)=x.1+x.width-pre.length by
      change x.1-pre.length+x.width=x.1+x.width-pre.length
      omega]
    rw [show x.1-pre.length-(c-pre.length)=x.1-c by omega,
      ih _ _ hEnd (fun v hv => hxs v (List.mem_cons_of_mem _ hv))]

/-- Strictness is needed only at the left entry: an ancestor
begins weakly earlier than the enclosing occurrence. -/
theorem ParseChange.restrict_to_context {p : Parse G X} {q : Parse G Y}
    (C : ParseContext G Y X) (hC : C.plug q=p) {l r : ℕ} (d : ParseChange p l r)
    (hl : C.prefixWord.length<l) (hr : r≤C.prefixWord.length+q.yield.length)
    (hlr : l≤r) :
    ∃ e : ParseChange q (l-C.prefixWord.length) (r-C.prefixWord.length), e.factor=d.factor := by
  let k := C.prefixWord.length
  have hxLoc (x : Located G) (hx : x∈d.edits) : k<x.1 ∧ x.1+x.width≤k+q.yield.length := by
    have hh := d.inside x hx
    exact ⟨hl.trans_le hh.1,hh.2.trans hr⟩
  let e : ParseChange q (l-k) (r-k) :=
    { edits := d.edits.map (shiftLoc k)
      sorted := by
        apply List.pairwise_map.mpr
        apply d.sorted.imp_of_mem
        intro x y hx hy hxy
        have hxk := (hxLoc x hx).1
        have hyk := (hxLoc y hy).1
        change x.1-k+x.width≤y.1-k
        omega
      inside := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        have hb := d.inside x hx
        have hk := (hxLoc x hx).1
        change l-k≤x.1-k ∧ x.1-k+x.width≤r-k
        omega
      actual := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        obtain ⟨D,hD,hOff⟩ := d.actual x hx
        have hh := hxLoc x hx
        obtain ⟨E,hE,hShift⟩ := ParseContext.inner_graft C q D x.2.2.before
          (hC.trans hD.symm) (by change k<_ ; rw [←hOff]; exact hh.1)
          (by change _+x.width≤k+_; rw [←hOff]; exact hh.2)
        exact ⟨E,hE,by change x.1-k=_; rw [hOff,hShift,Nat.add_sub_cancel_left]⟩ }
  have hLR : k≤r := hl.le.trans hlr
  have hCut : p.yield.take r=C.prefixWord++q.yield.take (r-k) := by
    rw [←hC,C.plug_yield,List.append_assoc,List.take_append_eq_append_take,
      List.take_of_length_le hLR,List.take_append_of_le_length (by omega : r-k≤q.yield.length)]
  refine ⟨e,?_⟩
  change renderEdits _ _ _ _ _=renderEdits (p.yield.take r) _ _ _ _
  rw [hCut]
  exact (render_remove_prefix C.prefixWord (q.yield.take (r-k)) d.edits l 0 hl.le
    (fun x hx => (hxLoc x hx).1.le)).symm

end P13.OneHole
