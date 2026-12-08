import P10.CompiledReference

namespace P10.Reconstruction

structure ReferenceFrame {S : Signature.{0}} {D : List (Term S)} (p : ForestPosition D) where
  symbol : S.Symbol
  args : Fin (S.arity symbol) → Term S
  addresses : Fin (S.arity symbol) → ForestPosition D
  value : (forestOccurrence D p).val.2 = .node symbol args
  children : p.children = List.ofFn addresses
  frame : ∀ j, (forestOccurrence D (addresses j)).val.2 = args j ∧
    (forestOccurrence D (addresses j)).val.1 =
      ((forestOccurrence D p).val.1).compose (.step symbol j (fun k _ => args k) .hole)

noncomputable def referenceFrame {S : Signature.{0}} {D : List (Term S)}
    (p : ForestPosition D) : ReferenceFrame p :=
  Classical.choice (by
    obtain ⟨f,c,a,hv,hc,hp⟩ := ForestPosition.child_frames p
    exact ⟨⟨f,c,a,hv,hc,hp⟩⟩)

noncomputable def CompiledReference.occurrence {S : Signature.{0}} {D : List (Term S)}
    (i : Fin (D.map Term.nodes).sum) : OccurrenceRow D :=
  forestOccurrence D ((forestNumber D).symm i)

theorem CompiledReference.occurrence_surjective {S : Signature.{0}} (D : List (Term S)) :
    Function.Surjective (@CompiledReference.occurrence S D) :=
  (forestOccurrence_surjective D).comp (forestNumber D).symm.surjective

noncomputable def CompiledReference.subtrees {S : Signature.{0}} {D : List (Term S)}
    {label : S.Symbol → Nat} {F : FlatForest (D.map Term.nodes).sum}
    (R : CompiledReference label D F) : FlatSubtrees F S label where
  value := fun i => (CompiledReference.occurrence i).val.2
  labelAt := fun i => (referenceFrame ((forestNumber D).symm i)).symbol
  childAt := fun i j => forestNumber D ((referenceFrame ((forestNumber D).symm i)).addresses j)
  unfoldValue i := by
    let p := (forestNumber D).symm i
    let r := referenceFrame p
    change (forestOccurrence D p).val.2 = .node r.symbol
      (fun j => (forestOccurrence D ((forestNumber D).symm (forestNumber D (r.addresses j)))).val.2)
    rw [r.value]
    congr 1
    funext j
    rw [Equiv.symm_apply_apply,(r.frame j).1]
  symbolStored i := by
    let p := (forestNumber D).symm i
    have h := (R.rows p).1
    rw [(referenceFrame p).value] at h
    simpa only [p,Equiv.apply_symm_apply] using h
  childrenStored i := by
    let p := (forestNumber D).symm i
    have h := (R.rows p).2
    rw [(referenceFrame p).children,List.map_ofFn] at h
    simpa only [p,Equiv.apply_symm_apply,Function.comp_def] using h

theorem CompiledReference.childOrder {S : Signature.{0}} {D : List (Term S)}
    {label : S.Symbol → Nat} {F : FlatForest (D.map Term.nodes).sum}
    (R : CompiledReference label D F) (i j : Fin (D.map Term.nodes).sum)
    (h : j ∈ (F.node i).children) : j < i := by
  let p := (forestNumber D).symm i
  have he := (R.rows p).2
  rw [Equiv.apply_symm_apply] at he
  rw [he] at h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  simpa only [p,Equiv.apply_symm_apply] using ForestPosition.children_lt p q hq

theorem CompiledReference.parent_iff_child {S : Signature.{0}} {D : List (Term S)}
    {label : S.Symbol → Nat} {F : FlatForest (D.map Term.nodes).sum}
    (R : CompiledReference label D F) (i q : Fin (D.map Term.nodes).sum) (slot : Nat) :
    (F.node i).parent = some (q,slot) ↔
      ∃ j : Fin (S.arity (R.subtrees.labelAt q)), R.subtrees.childAt q j = i ∧ j.val = slot := by
  let p := (forestNumber D).symm q
  have he := R.parents i p slot
  rw [Equiv.apply_symm_apply] at he
  rw [he,(referenceFrame p).children,List.map_ofFn,zipIdx_ofFn]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
    exact ⟨j,Fin.ext (Prod.mk.inj hj).1,(Prod.mk.inj hj).2⟩
  · rintro ⟨j,hj,hs⟩
    exact List.mem_ofFn.mpr ⟨j,Prod.ext (congrArg Fin.val hj) hs⟩

theorem CompiledReference.root_of_noParent {S : Signature.{0}} {D : List (Term S)}
    {label : S.Symbol → Nat} {F : FlatForest (D.map Term.nodes).sum}
    (R : CompiledReference label D F) (i : Fin (D.map Term.nodes).sum)
    (h : (F.node i).parent = none) : ((forestNumber D).symm i).IsRoot := by
  let p := (forestNumber D).symm i
  rcases ForestPosition.child_or_root p with hr | ⟨q,hq⟩
  · exact hr
  · rw [(referenceFrame q).children] at hq
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq
    have he : (F.node i).parent = some (forestNumber D q,j.val) := by
      apply (R.parents i q _).mpr
      rw [(referenceFrame q).children,List.map_ofFn,zipIdx_ofFn]
      refine List.mem_ofFn.mpr ⟨j,Prod.ext ?_ rfl⟩
      simpa only [p,Equiv.apply_symm_apply,Function.comp_def] using congrArg (fun x => (forestNumber D x).val) hj
    rw [h] at he
    contradiction

noncomputable def CompiledReference.typedParent {S : Signature.{0}} {D : List (Term S)}
    {label : S.Symbol → Nat} {F : FlatForest (D.map Term.nodes).sum}
    (R : CompiledReference label D F) (i : Fin (D.map Term.nodes).sum) :
    Option ((q : Fin (D.map Term.nodes).sum) × Fin (S.arity (R.subtrees.labelAt q))) :=
  match hp : (F.node i).parent with
  | none => none
  | some (q,s) => some ⟨q,Classical.choose ((R.parent_iff_child i q s).mp hp)⟩

theorem CompiledReference.typedParent_stored {S : Signature.{0}} {D : List (Term S)}
    {label : S.Symbol → Nat} {F : FlatForest (D.map Term.nodes).sum}
    (R : CompiledReference label D F) (i : Fin (D.map Term.nodes).sum) :
    (F.node i).parent = (R.typedParent i).map (fun b => (b.1,b.2.val)) := by
  unfold typedParent
  split
  · assumption
  · rename_i q slot hp
    exact hp.trans (congrArg (fun a => some (q,a))
      (Classical.choose_spec ((R.parent_iff_child i q slot).mp hp)).2.symm)

noncomputable def CompiledReference.parentData {S : Signature.{0}} {D : List (Term S)}
    {label : S.Symbol → Nat} {F : FlatForest (D.map Term.nodes).sum}
    (R : CompiledReference label D F) : FlatParentData R.subtrees where
  ctx := fun i => (CompiledReference.occurrence i).val.1
  parent := R.typedParent
  stored := R.typedParent_stored
  ordered i p j h := by
    have he := R.typedParent_stored i
    rw [h] at he
    have hchild := ((R.parent_iff_child i p j.val).mp he)
    obtain ⟨k,hk,_⟩ := hchild
    apply R.childOrder
    rw [R.subtrees.childrenStored]
    exact List.mem_ofFn.mpr ⟨k,hk⟩
  rootCtx i h := by
    have he := R.typedParent_stored i
    rw [h] at he
    exact ForestPosition.root_context _ (R.root_of_noParent i he)
  branchCtx i p j h := by
    have he := R.typedParent_stored i
    rw [h] at he
    obtain ⟨k,hki,hkj⟩ := (R.parent_iff_child i p j.val).mp he
    have hj : k = j := Fin.ext hkj
    subst k
    rw [← hki]
    let q := (forestNumber D).symm p
    let r := referenceFrame q
    change (forestOccurrence D ((forestNumber D).symm (forestNumber D (r.addresses j)))).val.1 =
      ((forestOccurrence D q).val.1).compose
        (.step r.symbol j
          (fun k _ => (forestOccurrence D ((forestNumber D).symm (forestNumber D (r.addresses k)))).val.2) .hole)
    simp only [Equiv.symm_apply_apply,(r.frame _).1]
    exact (r.frame j).2

end P10.Reconstruction
