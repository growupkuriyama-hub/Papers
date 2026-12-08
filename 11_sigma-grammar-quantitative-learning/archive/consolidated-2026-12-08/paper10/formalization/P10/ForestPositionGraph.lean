import P10.EmitterRowExact

namespace P10.Reconstruction

theorem TermPosition.directChildren_inside {S : Signature.{0}} {f : S.Symbol}
    {cs : Fin (S.arity f) → Term S} (j : Fin (S.arity f)) (p : TermPosition (cs j)) :
    directChildren (.node f cs) (.inl ⟨j,p⟩) =
      (directChildren (cs j) p).map (fun q => .inl ⟨j,q⟩) := by rw [directChildren]

theorem TermPosition.directChildren_root {S : Signature.{0}} {f : S.Symbol}
    (cs : Fin (S.arity f) → Term S) :
    directChildren (.node f cs) (.inr ()) =
      List.ofFn (fun j => .inl ⟨j,root (cs j)⟩) := by rw [directChildren]

theorem TermPosition.root_not_child {S : Signature.{0}} (t : Term S) (p : TermPosition t) :
    root t ∉ directChildren t p := by
  cases t with
  | node f cs =>
    rcases p with ⟨j,p⟩ | u
    · rw [directChildren_inside]
      rintro h
      obtain ⟨q,_,hq⟩ := List.mem_map.mp h
      exact Sum.noConfusion hq
    · cases u
      rw [directChildren_root]
      rintro h
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
      exact Sum.noConfusion hj

theorem TermPosition.child_or_root {S : Signature.{0}} (t : Term S) (p : TermPosition t) :
    p = root t ∨ ∃ q, p ∈ directChildren t q := by
  induction t with
  | node f cs ih =>
    rcases p with ⟨j,p⟩ | u
    · rcases ih j p with hp | ⟨q,hq⟩
      · subst p
        exact Or.inr ⟨.inr (),by rw [directChildren_root]; exact List.mem_ofFn.mpr ⟨j,rfl⟩⟩
      · exact Or.inr ⟨.inl ⟨j,q⟩,by rw [directChildren_inside]; exact List.mem_map.mpr ⟨p,hq,rfl⟩⟩
    · cases u
      exact Or.inl rfl

def ForestPosition.children {S : Signature.{0}} {D : List (Term S)}
    (p : ForestPosition D) : List (ForestPosition D) :=
  (TermPosition.directChildren D[p.1.val] p.2).map (fun q => ⟨p.1,q⟩)

def ForestPosition.IsRoot {S : Signature.{0}} {D : List (Term S)} (p : ForestPosition D) : Prop :=
  p.2 = TermPosition.root D[p.1.val]

theorem ForestPosition.root_context {S : Signature.{0}} {D : List (Term S)}
    (p : ForestPosition D) (h : p.IsRoot) : (forestOccurrence D p).val.1 = .hole := by
  change TermPosition.context D[p.1.val] p.2 = .hole
  rw [h,TermPosition.root_context]

theorem ForestPosition.child_or_root {S : Signature.{0}} {D : List (Term S)}
    (p : ForestPosition D) : p.IsRoot ∨ ∃ q : ForestPosition D, p ∈ q.children := by
  rcases p with ⟨i,p⟩
  rcases TermPosition.child_or_root D[i.val] p with hp | ⟨q,hq⟩
  · exact Or.inl hp
  · exact Or.inr ⟨⟨i,q⟩,List.mem_map.mpr ⟨p,hq,rfl⟩⟩

theorem ForestPosition.not_root_of_mem {S : Signature.{0}} {D : List (Term S)}
    (p q : ForestPosition D) (h : p ∈ q.children) : ¬p.IsRoot := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  intro hr
  change u = TermPosition.root D[q.1.val] at hr
  rw [hr] at hu
  exact TermPosition.root_not_child _ _ hu

theorem ForestPosition.children_lt {S : Signature.{0}} {D : List (Term S)}
    (p q : ForestPosition D) (h : q ∈ p.children) : forestNumber D q < forestNumber D p := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  change (forestNumber D ⟨p.1,q⟩).val < (forestNumber D p).val
  rcases p with ⟨i,p⟩
  rw [forestNumber_offset,forestNumber_offset]
  exact Nat.add_lt_add_left (TermPosition.number_child_lt _ _ _ hq) _

theorem ForestPosition.child_frames {S : Signature.{0}} {D : List (Term S)} (p : ForestPosition D) :
    ∃ (f : S.Symbol) (cs : Fin (S.arity f) → Term S)
      (addresses : Fin (S.arity f) → ForestPosition D),
      (forestOccurrence D p).val.2 = .node f cs ∧ p.children = List.ofFn addresses ∧
      ∀ j, (forestOccurrence D (addresses j)).val.2 = cs j ∧
        (forestOccurrence D (addresses j)).val.1 =
          ((forestOccurrence D p).val.1).compose (.step f j (fun k _ => cs k) .hole) := by
  obtain ⟨f,cs,a,hv,hc,hs⟩ := TermPosition.child_frames D[p.1.val] p.2
  refine ⟨f,cs,fun j => ⟨p.1,a j⟩,hv,?_,hs⟩
  rw [children,hc,List.map_ofFn]
  rfl

theorem emitForest_referenceRow {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S))
    (p : ForestPosition D) :
    (emitForest label D).rows.reverse[(forestNumber D p).val]? = some
      ⟨match (forestOccurrence D p).val.2 with | .node f _ => label f,
        p.children.map (fun q => (forestNumber D q).val)⟩ := by
  rw [emitForest_row_exact]
  congr 1
  unfold TermPosition.rawRow ForestPosition.children
  simp only [List.map_map,Function.comp_def,forestNumber_offset]
  rfl

end P10.Reconstruction
