import P10.EmitterRootOffsets
namespace P10.Reconstruction

@[simp] theorem TermPosition.root_value {S : Signature.{0}} (t : Term S) :
    value t (root t) = t := by cases t; exact value_inr

@[simp] theorem TermPosition.root_context {S : Signature.{0}} (t : Term S) :
    context t (root t) = .hole := by cases t; exact context_inr

theorem TermPosition.child_frames {S : Signature.{0}} (t : Term S) (p : TermPosition t) :
    ∃ (f : S.Symbol) (cs : Fin (S.arity f) → Term S)
      (addresses : Fin (S.arity f) → TermPosition t),
      value t p = .node f cs ∧ directChildren t p = List.ofFn addresses ∧
      ∀ j, value t (addresses j) = cs j ∧
        context t (addresses j) =
          (context t p).compose (.step f j (fun k _ => cs k) .hole) := by
  induction t with
  | node g ds ih =>
    rcases p with ⟨i,p⟩ | u
    · obtain ⟨f,cs,atPos,hv,hchildren,hframe⟩ := ih i p
      refine ⟨f,cs,fun j => .inl ⟨i,atPos j⟩,(value_inl i p).trans hv,?_,?_⟩
      · rw [directChildren]
        change (directChildren (ds i) p).map (fun u => (Sum.inl ⟨i,u⟩ : TermPosition (.node g ds))) = _
        rw [hchildren,List.map_ofFn]
        rfl
      · intro j
        have ⟨he,hc⟩ := hframe j
        rw [value_inl,context_inl,context_inl,he,hc]
        exact ⟨rfl,rfl⟩
    · cases u
      refine ⟨g,ds,fun j => .inl ⟨j,root (ds j)⟩,value_inr,?_,?_⟩
      · rw [directChildren]
      · intro j
        simp [Context.compose]

end P10.Reconstruction
