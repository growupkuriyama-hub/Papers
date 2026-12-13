import P13.LocalChangeWord
import P13.ShortReaching

/-! Compose localized changes across adjacent original intervals.
In particular, the two shortened exteriors of an arbitrary
middle change can be prepared in the original subtree, so they
cost its original height, not the height after replacement. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod CutFrontier

variable {A : Type*}

theorem renderEdits_const (source : List A) (b : Bool) (xs : List (OriginEdit A)) (c i j : ℕ) :
    renderEdits source (fun _ => b) xs c i=renderEdits source (fun _ => b) xs c j := by
  induction xs generalizing c i j with
  | nil => rfl
  | cons e es ih => simp only [renderEdits,ih e.stop (i+1) (j+1)]

theorem renderEdits_join (source : List A) (pick : ℕ→Bool)
    (xs ys : List (OriginEdit A)) (cursor i m : ℕ) (hc : cursor≤m)
    (hL : ∀ e∈xs, e.start≤m ∧ e.stop≤m) (hR : ∀ e∈ys, m≤e.start) :
    renderEdits source pick (xs++ys) cursor i =
      renderEdits (source.take m) pick xs cursor i ++ renderEdits source pick ys m (i+xs.length) := by
  induction xs generalizing cursor i with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.add_zero,renderEdits,List.drop_take]
    exact render_trim_left source pick ys cursor i m hc hR
  | cons x xs ih =>
    have hx := hL x List.mem_cons_self
    have hTail := ih x.stop (i+1) hx.2 (fun e he => hL e (List.mem_cons_of_mem _ he))
    have hslice : slice (source.take m) cursor (x.start-cursor)=slice source cursor (x.start-cursor) := by
      unfold slice
      rw [List.drop_take,List.take_take,Nat.min_eq_left (Nat.sub_le_sub_right hx.1 cursor)]
    simp only [List.cons_append,renderEdits,hTail,hslice,List.length_cons,List.append_assoc]
    rw [show i+1+xs.length=i+(xs.length+1) by omega]

variable {N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G Y}

namespace ParseChange

theorem factor_append {l m r : ℕ} (d : ParseChange p l m) (e : ParseChange p m r)
    (hl : l≤m) (hr : m≤r) :
    (d.append e hl hr).factor=d.factor++e.factor := by
  have hD (w : OriginEdit A) (hw : w∈d.edits.map locatedEdit) : w.start≤m ∧ w.stop≤m := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact ⟨(Nat.le_add_right _ _).trans (d.inside v hv).2,(d.inside v hv).2⟩
  have hE (w : OriginEdit A) (hw : w∈e.edits.map locatedEdit) : m≤w.start := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact (e.inside v hv).1
  simp only [factor,append,List.map_append]
  rw [renderEdits_join _ _ _ _ _ _ _ hl hD hE,List.take_take,Nat.min_eq_left hr]
  rw [renderEdits_const _ true _ m (0+(d.edits.map locatedEdit).length) 0]

/-- Reach any edited middle factor through a context of cost at
most 2H₀+N*T. The short exteriors are valid grafts on the same
original parse, regardless of the edited middle's final height. -/
theorem short_outer_context [Fintype N] {l r T : ℕ} (p : Parse G Y)
    (C : ParseContext G Y X) (hX : X∈G.initial) (short : ShortChoice G T)
    (d : ParseChange p l r) (hlr : l≤r) (hr : r≤p.yield.length) :
    ∃ left right : Word A, left.length+right.length≤2*((2*p.height+1)*T)+Fintype.card N*T ∧
      left*FreeMonoid.ofList d.factor*right∈G.lang := by
  obtain ⟨D,hD⟩ := Reaching.simple_short_context C short
  obtain ⟨f,hf⟩ := factor_short p short (l:=0) (r:=l) (Nat.zero_le _) (hlr.trans hr)
  obtain ⟨g,hg⟩ := factor_short p short (l:=r) (r:=p.yield.length) hr le_rfl
  let all := (f.append d (Nat.zero_le _) hlr).append g (Nat.zero_le _) hr
  obtain ⟨q,hq⟩ := all.derives short
  have hfactors : all.factor=f.factor++d.factor++g.factor := by
    simp only [all,factor_append]
  have hResult : all.result=all.factor := by
    rw [all.result_split (Nat.zero_le _)]
    simp only [List.take_zero,List.nil_append,List.drop_length,List.append_nil]
  rw [hResult,hfactors] at hq
  refine ⟨FreeMonoid.ofList (D.prefixWord++f.factor),FreeMonoid.ofList (g.factor++D.suffixWord),?_,?_⟩
  · change (D.prefixWord++f.factor).length+(g.factor++D.suffixWord).length≤_
    simp only [List.length_append]
    have hf' := hf
    have hg' := hg
    omega
  · have hw := D.plug_mem_lang hX q
    rw [hq,FreeMonoid.ofList_append,FreeMonoid.ofList_append] at hw
    simpa only [FreeMonoid.ofList_append,mul_assoc] using hw

end ParseChange
end P13.OneHole
