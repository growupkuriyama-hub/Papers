import P13.SparseExpandedRule

/-! Goodness of the transformed rules: a fresh child cannot appear
twice, and two adjacent old children decode to the same adjacent
old variables at the same row. -/
namespace P13.MCFG.LiteralBlocks

variable {A : Type*} {r d k : ℕ} {ar : Fin r→ℕ}

private theorem pmap_adjacent {B C : Type*} {P : B→Prop}
    (m : ∀ x,P x→C) (xs : List B) (ok : ∀ x∈xs,P x)
    (before after : List C) (v w : C)
    (he : xs.pmap m ok=before++v::w::after) :
    ∃ (l t : List B) (a b : B) (ha : P a) (hb : P b),
      xs=l++a::b::t ∧ m a ha=v ∧ m b hb=w := by
  induction before generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      cases xs with
      | nil => simp at he
      | cons y ys =>
        simp only [List.pmap_cons,List.nil_append,List.cons.injEq] at he
        exact ⟨[],ys,x,y,ok x (List.mem_cons_self ..),ok y (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          rfl,he.1,he.2.1⟩
  | cons z zs ih =>
    cases xs with
    | nil => simp at he
    | cons x xs =>
      simp only [List.pmap_cons,List.cons_append,List.cons.injEq] at he
      obtain ⟨l,t,a,b,ha,hb,he',hh₁,hh₂⟩ := ih xs (fun a ha => ok a (List.mem_cons_of_mem _ ha)) he.2
      exact ⟨x::l,t,a,b,ha,hb,congrArg (x::·) he',hh₁,hh₂⟩

theorem expanded_nonAdjacent (p : Rule A d ar) (hN : p.NonAdjacent) :
    (expanded p).NonAdjacent := by
  intro i before after v w h
  let ys := (tags p)[i.val]'(by rw [tags_length]; exact i.isLt)
  let k := (lettersList p).length
  have hFits (z : Tag ar) (hz : z∈ys) : fitsTag k z :=
    taggedRows_fit (packed p) z (List.mem_flatten.mpr ⟨ys,List.getElem_mem _,hz⟩)
  change sparseBody p i=before++[Sum.inr v,Sum.inr w]++after at h
  rw [sparseBody_spec] at h
  rw [List.append_assoc] at h
  change ys.pmap (fun z hz => Sum.inr (slotForTag k z hz)) hFits=before++Sum.inr v::Sum.inr w::after at h
  obtain ⟨l,t,a,b,ha,hb,hTags,hV,hW⟩ :=
    pmap_adjacent _ _ _ before after (Sum.inr v) (Sum.inr w) h
  have ev : slotForTag k a ha=v := Sum.inr.inj hV
  have ew : slotForTag k b hb=w := Sum.inr.inj hW
  rw [←ev,←ew]
  cases a with
  | inl a =>
    cases b with
    | inr b => exact Ne.symm (old_fresh_children_ne b (⟨a,ha⟩ : Fin k))
    | inl b =>
      intro he
      have eq : a=b := by
        have he' := congrArg (fun x : Fin (r+k) => x.val) he
        change r+a=r+b at he'
        omega
      subst b
      have hNodup : (blockIds ys).Nodup := by
        have hS : List.Sublist ys (tags p).flatten := List.sublist_flatten_of_mem (List.getElem_mem _)
        exact (tag_fresh_disjoint 0 (packed p)).sublist (hS.filterMap _)
      rw [hTags] at hNodup
      change (List.filterMap _ (l++Sum.inl a::Sum.inl a::t)).Nodup at hNodup
      simp only [List.filterMap_append,List.filterMap_cons,Sum.elim_inl,Option.some.injEq,
        List.nodup_append] at hNodup
      exact (List.nodup_cons.mp hNodup.2.1).1 (List.mem_cons_self ..)
  | inr a =>
    cases b with
    | inl b => exact old_fresh_children_ne a (⟨b,hb⟩ : Fin k)
    | inr b =>
      have hDec := reader_row p i
      change readTagged (reader p) ys=p.body i at hDec
      rw [hTags] at hDec
      have hDec' : p.body i=readTagged (reader p) l++[Sum.inr a,Sum.inr b]++readTagged (reader p) t := by
        rw [←hDec]
        simp only [readTagged,List.flatMap_append,List.flatMap_cons,Sum.elim_inr,List.singleton_append,
          List.cons_append,List.nil_append,List.append_assoc]
      intro he
      apply hN i (readTagged (reader p) l) (readTagged (reader p) t) a b hDec'
      exact (old_child_eq_iff (k:=k) a b.1).mp he

end P13.MCFG.LiteralBlocks
