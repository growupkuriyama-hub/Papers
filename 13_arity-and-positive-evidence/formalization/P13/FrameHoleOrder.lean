import P13.MCFGOuterTape
import P13.CompletionOrderedHeads
import Mathlib.Data.List.Chain

/-! The one-occurrence frame carries component indices in their
original order, even if ancestor rules interleave different children. -/
namespace P13.MCFG.TreeFrame
open P11.FixedTyping P13.Completion

variable {A N : Type*} {G : Grammar A N}
variable {n d : ℕ} {arity : Fin n→ℕ}

private def expand (ins : ∀ j, Fin (arity j)→List (Token A d)) :
    List (Symbol A arity)→List (Token A d) :=
  List.flatMap (fun x => match x with
    | .inl a => [.letter a]
    | .inr v => ins v.1 v.2)

theorem hole_ids_append (p q : List (Token A d)) : headIds (p++q)=headIds p++headIds q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp only [List.cons_append,headIds,ih]

private theorem text_has_no_holes (p : List A) :
    headIds (p.map (Token.letter : A→Token A d))=[] := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

private theorem expand_flatten (ins : ∀ j, Fin (arity j)→List (Token A d))
    (p : List (List (Symbol A arity))) :
    (p.map (expand ins)).flatten=expand ins p.flatten := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    simpa only [expand,List.map_cons,List.flatten_cons,List.flatMap_append] using
      congrArg (expand ins r ++ ·) ih

private theorem active_ids (base : ∀ j, Fin (arity j)→List A)
    (j : Fin n) (own : Fin (arity j)→List (Token A d)) (p : List (Symbol A arity)) :
    headIds (expand (Function.update (fun i k => (base i k).map Token.letter) j own) p) =
      ((readVars p).filter (fun v => decide (v.1=j))).flatMap
        (fun v => headIds ((Function.update (fun i k => (base i k).map Token.letter) j own) v.1 v.2)) := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    cases z with
    | inl a => exact ih
    | inr v =>
      let ins := Function.update (fun i k => (base i k).map Token.letter) j own
      change headIds (ins v.1 v.2++expand ins p) =
        ((v::readVars p).filter (fun v => decide (v.1=j))).flatMap (fun v => headIds (ins v.1 v.2))
      rw [hole_ids_append,ih]
      by_cases hv : v.1=j
      · simp only [List.filter_cons,decide_eq_true hv,if_true,List.flatMap_cons,ins]
      · simp only [List.filter_cons,decide_eq_false hv,Bool.false_eq_true,if_false,ins,
          Function.update_of_ne hv,text_has_no_holes,List.nil_append]

private theorem ids_flatten (p : List (List (Token A d))) :
    headIds p.flatten=(p.map headIds).flatten := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    simp only [List.flatten_cons,List.map_cons,hole_ids_append,ih]

theorem frame_holes_in_order (good : G.Good) {X Y : N} (F : TreeFrame G X Y) :
    headIds (List.ofFn F.tape).flatten=List.finRange (G.fan Y) := by
  induction F with
  | hole X =>
    rw [ids_flatten,List.map_ofFn]
    let l := List.finRange (G.fan X)
    change (List.ofFn (fun i : Fin (G.fan X) => [i])).flatten=l
    have he : List.ofFn (fun i : Fin (G.fan X) => [i])=l.map (·::[]) :=
      (List.map_ofFn (g:=(·::[])) (f:=id)).symm
    rw [he]
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (a::·) ih
  | @node X Y r legal kids j inner ih =>
    let base (i : Fin r.rank) (k : Fin (G.fan (r.child i))) := ((kids i).eval k).val.toList
    let ins := Function.update (fun i k => (base i k).map Token.letter) j inner.tape
    change headIds (List.ofFn fun k => expand ins (r.template.body k)).flatten=_
    have hExpand : List.ofFn (fun k => expand ins (r.template.body k)) =
        (List.ofFn r.template.body).map (expand ins) :=
      (List.map_ofFn r.template.body (expand ins)).symm
    rw [hExpand,expand_flatten,active_ids base j inner.tape,(good X r legal).1 j,List.flatMap,
      List.map_ofFn,Function.comp_def]
    simp only [Function.update_self,←List.map_ofFn (g:=headIds),←ids_flatten]
    simpa only [ids_flatten,List.map_ofFn,Function.comp_def] using ih

def IsLiteral (z : Token A d) : Prop := ∃ a, z=Token.letter a

def Separated (p : List (Token A d)) : Prop :=
  p.Chain' (fun a b => IsLiteral a ∨ IsLiteral b)

private theorem all_letters (cs : List A) :
    ∀ z∈cs.map (Token.letter : A→Token A d), IsLiteral z := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨a,rfl⟩

private theorem separated_of_literals {p : List (Token A d)}
    (hp : ∀ z∈p, IsLiteral z) : Separated p := by
  apply List.chain'_iff_forall_rel_of_append_cons_cons.mpr
  intro a b u v he
  left
  apply hp
  rw [he]
  exact List.mem_append_right _ List.mem_cons_self

private def inChild (j : Fin n) : Symbol A arity→Prop
  | .inl _ => False
  | .inr v => v.1=j

private theorem frame_tape_properties (good : G.Good) {X Y : N} (F : TreeFrame G X Y) :
    ∀ i : Fin (G.fan X), (F.tape i)≠[] ∧ Separated (F.tape i) := by
  induction F with
  | hole X => intro i; exact ⟨by simp [tape],List.chain'_singleton _⟩
  | @node X Y r legal kids j inner ih =>
    intro i
    let base (k : Fin r.rank) (l : Fin (G.fan (r.child k))) := ((kids k).eval l).val.toList
    let ins := Function.update (fun k l => (base k l).map Token.letter) j inner.tape
    let one : Symbol A (fun k : Fin r.rank => G.fan (r.child k)) → List (Token A (G.fan Y)) :=
      fun | .inl a => [.letter a] | .inr v => ins v.1 v.2
    have clean : ∀ z, ¬inChild j z → ∀ u∈one z, IsLiteral u := by
      intro z hz u hu
      cases z with
      | inl a =>
        have he : u=Token.letter a := List.mem_singleton.mp hu
        exact ⟨a,he⟩
      | inr v =>
        change v.1≠j at hz
        change u∈ ins v.1 v.2 at hu
        rw [show ins v.1 v.2=(base v.1 v.2).map Token.letter from by simp only [ins,Function.update_of_ne hz]] at hu
        exact all_letters _ _ hu
    have hOne : ∀ z, one z≠[] ∧ Separated (one z) := by
      intro z
      cases z with
      | inl a => exact ⟨by simp [one],List.chain'_singleton _⟩
      | inr v =>
        rcases v with ⟨b,k⟩
        by_cases hb : b=j
        · subst b
          simpa only [one,ins,Function.update_self] using ih k
        · have hN : base b k≠[] := by
            change ((kids b).eval k).val.toList≠[]
            intro he
            exact ((kids b).eval k).property ((FreeMonoid.ofList_toList _).symm.trans (congrArg FreeMonoid.ofList he))
          refine ⟨?_,separated_of_literals (clean (.inr ⟨b,k⟩) hb)⟩
          intro hh
          exact hN (List.map_eq_nil_iff.mp (by simpa only [one,ins,Function.update_of_ne hb] using hh))
    let row := r.template.body i
    change expand ins row≠[] ∧ Separated (expand ins row)
    have hex : expand ins row = row.flatMap one := by
      unfold expand
      congr 1
      funext z
      cases z <;> rfl
    rw [hex,List.flatMap_def]
    have hNon : []∉row.map one := by
      intro hm
      obtain ⟨z,_,hz⟩ := List.mem_map.mp hm
      exact (hOne z).1 hz
    refine ⟨?_,?_⟩
    · cases hR : row with
      | nil => exact (r.template.positive i hR).elim
      | cons z zs =>
        intro he
        exact (hOne z).1 (List.append_eq_nil_iff.mp he).1
    · unfold Separated
      apply (List.chain'_flatten hNon).mpr
      refine ⟨?_,?_⟩
      · intro l hl
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hl
        exact (hOne z).2
      · rw [List.chain'_map]
        have hn : row.Chain' (fun a b => ¬(inChild j a ∧ inChild j b)) := by
          apply List.chain'_iff_forall_rel_of_append_cons_cons.mpr
          intro a b p q he hh
          cases a with
          | inl _ => exact hh.1
          | inr a =>
            cases b with
            | inl _ => exact hh.2
            | inr b =>
              exact (good X r legal).2 i p q a b (by rw [List.append_assoc]; exact he)
                (hh.1.trans hh.2.symm)
        exact hn.imp (fun a b hab x hx y hy => by
          classical
          by_cases ha : inChild j a
          · exact .inr (clean b (fun hb => hab ⟨ha,hb⟩) _ (List.mem_of_mem_head? hy))
          · exact .inl (clean a ha _ (List.mem_of_mem_getLast? hx)))

theorem frame_tape_separated (good : G.Good) {X Y : N} (F : TreeFrame G X Y)
    (i : Fin (G.fan X)) : Separated (F.tape i) :=
  (frame_tape_properties good F i).2

end P13.MCFG.TreeFrame
