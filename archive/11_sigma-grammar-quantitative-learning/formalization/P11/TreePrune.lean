import P11.SourceRuleBridge

namespace P11.GroundTrees

mutual
  /- A cut can replace a whole subtree with a parameter in [0,k).
     Terminal edges not cut are preserved in order. -/
  inductive Prunes (k : Nat) : Tree → Tree → Prop where
    | hole (i : Nat) (hi : i < k) (s : Tree) : Prunes k (parameter i) s
    | keep (f : Nat) {xs ys : List Tree} : PrunesForest k xs ys →
      Prunes k (.node f xs) (.node f ys)
  inductive PrunesForest (k : Nat) : List Tree → List Tree → Prop where
    | nil : PrunesForest k [] []
    | cons {x y : Tree} {xs ys : List Tree} :
      Prunes k x y → PrunesForest k xs ys → PrunesForest k (x::xs) (y::ys)
end

mutual
  theorem Prunes.refl (k : Nat) : ∀ t : Tree, Prunes k t t
    | .node f ts => .keep f (PrunesForest.refl k ts)
  theorem PrunesForest.refl (k : Nat) : ∀ ts : List Tree, PrunesForest k ts ts
    | [] => .nil
    | t::ts => .cons (Prunes.refl k t) (PrunesForest.refl k ts)
end

mutual
  theorem Prunes.trans {k : Nat} {a b c : Tree} (h : Prunes k a b) (g : Prunes k b c) :
      Prunes k a c := by
    cases h with
    | hole i hi _ => exact .hole i hi _
    | keep f hs =>
      cases g with
      | hole i hi _ => cases hs; exact .hole i hi _
      | keep _ ht => exact .keep f (PrunesForest.trans hs ht)
  theorem PrunesForest.trans {k : Nat} {as bs cs : List Tree}
      (h : PrunesForest k as bs) (g : PrunesForest k bs cs) : PrunesForest k as cs := by
    cases h with
    | nil => cases g; exact .nil
    | cons h₁ h₂ => cases g with
      | cons g₁ g₂ => exact .cons (Prunes.trans h₁ g₁) (PrunesForest.trans h₂ g₂)
end

theorem PrunesForest.mem_right {k : Nat} {xs ys : List Tree}
    (h : PrunesForest k xs ys) {x : Tree} (hx : x ∈ xs) :
    ∃ y ∈ ys, Prunes k x y := by
  cases h with
  | nil => simp at hx
  | cons hab hs =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_,List.mem_cons_self,hab⟩
    · obtain ⟨y,hy,hp⟩ := PrunesForest.mem_right hs hx
      exact ⟨y,List.mem_cons_of_mem _ hy,hp⟩

def Fragment (k : Nat) (s t : Tree) : Prop :=
  ∃ u, Subtree u t ∧ Prunes k s u

theorem sub_of_prune {k : Nat} {x y z : Tree} (h : Subtree x y) (g : Prunes k y z) :
    Fragment k x z := by
  induction h generalizing z with
  | refl => exact ⟨z,.refl z,g⟩
  | descend hy hs ih =>
    cases g with
    | hole i hi _ => simp at hy
    | keep f hforest =>
      obtain ⟨v,hv,hpv⟩ := hforest.mem_right hy
      obtain ⟨u,hu,hpu⟩ := ih hpv
      exact ⟨u,.descend hv hu,hpu⟩

theorem Fragment.trans {k : Nat} {a b c : Tree} (h : Fragment k a b) (g : Fragment k b c) :
    Fragment k a c := by
  obtain ⟨x,hx,hax⟩ := h
  obtain ⟨y,hy,hby⟩ := g
  obtain ⟨z,hz,hxz⟩ := sub_of_prune hx hby
  exact ⟨z,hz.trans hy,hax.trans hxz⟩

theorem Fragment.of_subtree {k : Nat} {s t : Tree} (h : Subtree s t) : Fragment k s t :=
  ⟨s,h,Prunes.refl k s⟩

theorem Fragment.of_prune {k : Nat} {s t : Tree} (h : Prunes k s t) : Fragment k s t :=
  ⟨t,.refl _,h⟩

namespace MarkerDecoder

mutual
  theorem skeleton_prunes (k : Nat) :
      ∀ b : Body, (∀ jt ∈ arguments b, jt.1 < k) → Prunes k (skeleton b) (expandBody b)
    | .slot j t,h => .hole j (h (j,t) List.mem_cons_self) _
    | .term _ bs,h => .keep _ (skeletonForest_prunes k bs h)
  theorem skeletonForest_prunes (k : Nat) :
      ∀ bs : List Body, (∀ jt ∈ argumentsForest bs, jt.1 < k) →
        PrunesForest k (skeletonForest bs) (expandBodyForest bs)
    | [],_ => .nil
    | b::bs,h => .cons
        (skeleton_prunes k b (fun jt hj => h jt (List.mem_append_left _ hj)))
        (skeletonForest_prunes k bs (fun jt hj => h jt (List.mem_append_right _ hj)))
end

/- Each nested operand occurrence is a fragment of the expanded
    application; membership is tracked by occurrence, not by a distinct
    tree or operand value. -/
mutual
  theorem operand_fragment (k : Nat) {ranks : Nat → Option Nat} {a : Operand} :
      ∀ t : Template, localValid ranks t → (∀ x ∈ operands t, x.rank ≤ k) →
        a ∈ operands t → Fragment k a.tree (expand t)
    | .param _,_,_,h => by simp [operands] at h
    | .term f ts,hv,hk,h => by
      obtain ⟨s,hs,hp⟩ := operandForest_fragment k ts hv.2 hk h
      exact hp.trans (Fragment.of_subtree (.descend hs (.refl _)))
    | .call i b,hv,hk,h => by
      rcases List.mem_cons.mp h with ha | ha
      · subst a
        apply Fragment.of_prune
        apply skeleton_prunes
        intro jt hj
        have hr := hk _ List.mem_cons_self
        have hmem : jt.1 ∈ (arguments b).map Prod.fst := List.mem_map_of_mem hj
        have hb := List.mem_range.mp (hv.1.mem_iff.mp hmem)
        rw [List.length_map] at hb
        exact lt_of_lt_of_le hb hr
      · exact operandArgs_fragment k b hv.2
          (fun x hx => hk x (List.mem_cons_of_mem _ hx)) ha
  theorem operandForest_fragment (k : Nat) {ranks : Nat → Option Nat} {a : Operand} :
      ∀ ts : List Template, localValidForest ranks ts → (∀ x ∈ operandsForest ts, x.rank ≤ k) →
        a ∈ operandsForest ts → ∃ s ∈ expandForest ts, Fragment k a.tree s
    | [],_,_,h => by simp [operandsForest] at h
    | t::ts,hv,hk,h => by
      rcases List.mem_append.mp h with ha | ha
      · exact ⟨_,List.mem_cons_self,operand_fragment k t hv.1
          (fun x hx => hk x (List.mem_append_left _ hx)) ha⟩
      · obtain ⟨s,hs,hf⟩ := operandForest_fragment k ts hv.2
          (fun x hx => hk x (List.mem_append_right _ hx)) ha
        exact ⟨s,List.mem_cons_of_mem _ hs,hf⟩
  theorem operandArgs_fragment (k : Nat) {ranks : Nat → Option Nat} {a : Operand} :
      ∀ b : Body, localValidBody ranks b → (∀ x ∈ operandsArgs b, x.rank ≤ k) →
        a ∈ operandsArgs b → Fragment k a.tree (expandBody b)
    | .slot _ t,hv,hk,h => operand_fragment k t hv hk h
    | .term f ts,hv,hk,h => by
      obtain ⟨s,hs,hp⟩ := operandArgsForest_fragment k ts hv.2 hk h
      exact hp.trans (Fragment.of_subtree (.descend hs (.refl _)))
  theorem operandArgsForest_fragment (k : Nat) {ranks : Nat → Option Nat} {a : Operand} :
      ∀ ts : List Body, localValidBodyForest ranks ts →
        (∀ x ∈ operandsArgsForest ts, x.rank ≤ k) →
        a ∈ operandsArgsForest ts → ∃ s ∈ expandBodyForest ts, Fragment k a.tree s
    | [],_,_,h => by simp [operandsArgsForest] at h
    | b::bs,hv,hk,h => by
      rcases List.mem_append.mp h with ha | ha
      · exact ⟨_,List.mem_cons_self,operandArgs_fragment k b hv.1
          (fun x hx => hk x (List.mem_append_left _ hx)) ha⟩
      · obtain ⟨s,hs,hf⟩ := operandArgsForest_fragment k bs hv.2
          (fun x hx => hk x (List.mem_append_right _ hx)) ha
        exact ⟨s,List.mem_cons_of_mem _ hs,hf⟩
end

end MarkerDecoder
end P11.GroundTrees
