import P13.ParseChange

/-! Localizing a replay to a half-open original interval. Equal
exteriors really come from the same source tree, not an equality
of observed types. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod CutFrontier

variable {A : Type*}

private theorem take_slice_before (word : List A) {c j r : ℕ} (h : j≤r) :
    slice (word.take r) c (j-c)=slice word c (j-c) := by
  unfold slice
  rw [List.drop_take,List.take_take,Nat.min_eq_left (Nat.sub_le_sub_right h c)]

theorem render_trim_right (source : List A) (pick : ℕ→Bool) (es : List (OriginEdit A))
    (cur i r : ℕ) (hc : cur≤r) (hib : ∀ w∈es, w.start≤r ∧ w.stop≤r) :
    renderEdits source pick es cur i =
      renderEdits (source.take r) pick es cur i ++ source.drop r := by
  induction es generalizing cur i with
  | nil =>
    simp only [renderEdits,List.drop_take]
    exact drop_decompose source hc
  | cons w es ih =>
    have hw := hib w List.mem_cons_self
    have ht : ∀ x∈es, x.start≤r ∧ x.stop≤r := fun x h => hib x (List.mem_cons_of_mem _ h)
    simp only [renderEdits,take_slice_before source hw.1,ih w.stop (i+1) hw.2 ht,List.append_assoc]

theorem render_trim_left (source : List A) (pick : ℕ→Bool) (es : List (OriginEdit A))
    (cur i l : ℕ) (hc : cur≤l) (hib : ∀ w∈es, l≤w.start) :
    renderEdits source pick es cur i =
      slice source cur (l-cur) ++ renderEdits source pick es l i := by
  cases es with
  | nil => exact drop_decompose source hc
  | cons w es =>
    have hw := hib w List.mem_cons_self
    simp only [renderEdits]
    rw [←slice_chain source hc hw]
    simp only [List.append_assoc]

variable {N : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}

namespace ParseChange

/-- The exact new middle word, including all unchanged letters
between its selected subtrees. -/
def factor {l r : ℕ} (d : ParseChange p l r) : List A :=
  renderEdits (p.yield.take r) (fun _ => true) (d.edits.map locatedEdit) l 0

theorem result_split {l r : ℕ} (d : ParseChange p l r) (h : l≤r) :
    d.result=p.yield.take l++d.factor++p.yield.drop r := by
  have hL (w : OriginEdit A) (hw : w∈d.edits.map locatedEdit) : l≤w.start := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact (d.inside x hx).1
  have hR (w : OriginEdit A) (hw : w∈d.edits.map locatedEdit) : w.start≤r ∧ w.stop≤r := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    have hs := (d.inside x hx).2
    exact ⟨(Nat.le_add_right _ _).trans hs,hs⟩
  rw [result,renderLocated_eq_edits,render_trim_left p.yield _ _ 0 0 l (Nat.zero_le _) hL,
    render_trim_right p.yield _ _ l 0 r h hR]
  simp only [slice,List.drop_zero,Nat.sub_zero,List.append_assoc,factor]

theorem factor_mem_shared {l r : ℕ} (d : ParseChange p l r) (h : l≤r) (hX : X∈G.initial)
    (short : ShortChoice G T) :
    FreeMonoid.ofList (p.yield.take l) * FreeMonoid.ofList d.factor *
      FreeMonoid.ofList (p.yield.drop r) ∈ G.lang := by
  obtain ⟨q,hq⟩ := d.derives short
  rw [←FreeMonoid.ofList_append,←FreeMonoid.ofList_append,←d.result_split h,←hq]
  exact q.mem_lang hX

private theorem render_tiled (source : List A) {l r : ℕ} {xs : List (Located G)}
    (hTile : Tiles l r xs) :
    renderEdits (source.take r) (fun _ => true) (xs.map locatedEdit) l 0=spelling xs true := by
  have go (i : ℕ) :
      renderEdits (source.take r) (fun _ => true) (xs.map locatedEdit) l i=spelling xs true := by
    induction xs generalizing l i with
    | nil =>
      have hr : l=r := hTile
      subst l
      simp only [List.map_nil,renderEdits,spelling,List.flatMap_nil,List.drop_take_self]
    | cons w ws ih =>
      obtain ⟨hs,ht⟩ := hTile
      simp only [List.map_cons,renderEdits,locatedEdit,hs,Nat.sub_self,slice,List.take_zero,List.nil_append,
        spelling,List.flatMap_cons]
      exact congrArg (w.2.word true ++ ·) (ih ht (i+1))
  exact go 0

theorem factor_of_cover {l r : ℕ} (d : ParseChange p l r) (hTile : Tiles l r d.edits) :
    d.factor=spelling d.edits true := render_tiled p.yield hTile

theorem factor_short {l r : ℕ} (p : Parse G X) (short : ShortChoice G T)
    (h : l≤r) (hr : r≤p.yield.length) :
    ∃ d : ParseChange p l r, d.factor.length≤(2*p.height+1)*T := by
  obtain ⟨d,hd,ht⟩ := short_interval p short h hr
  exact ⟨d,by rwa [d.factor_of_cover ht]⟩

end ParseChange
end P13.OneHole
