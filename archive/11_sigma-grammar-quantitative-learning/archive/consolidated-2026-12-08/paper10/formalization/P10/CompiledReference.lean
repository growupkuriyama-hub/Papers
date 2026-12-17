import P10.ForestPositionGraph
import P10.EmitterLinksExact
import P10.FlatParentCertificate

namespace P10.Reconstruction

theorem compileFlatSample_eq_checked {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) :
    compileFlatSample label D = toCheckedFlat (emitForest label D) (D.map Term.nodes).sum := by
  have aux (e : OccurrenceEmission) (n : Nat) (h : e.next = n) :
      (h ▸ toCheckedFlat e e.next : Option (FlatForest n)) = toCheckedFlat e n := by
    cases h
    rfl
  exact aux _ _ (emitForest_meter label D).1

structure CompiledReference {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) (F : FlatForest (D.map Term.nodes).sum) : Prop where
  rows : ∀ p : ForestPosition D,
    (F.node (forestNumber D p)).symbol =
      (match (forestOccurrence D p).val.2 with | .node f _ => label f) ∧
    (F.node (forestNumber D p)).children = p.children.map (forestNumber D)
  parents : ∀ i (p : ForestPosition D) slot,
    (F.node i).parent = some (forestNumber D p, slot) ↔
      (i.val,slot) ∈ (p.children.map (fun q => (forestNumber D q).val)).zipIdx

theorem compileFlatSample_reference {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) :
    ∃ F, compileFlatSample label D = some F ∧ CompiledReference label D F := by
  let e := emitForest label D
  let n := (D.map Term.nodes).sum
  have hn : e.next = n := (emitForest_meter label D).1
  have hs : e.rows.length = n := (emitForest_meter label D).2.1
  obtain ⟨ps,hps,hexact⟩ := rawParents_exact e hn (emitForest_ordered label D)
    (emitForest_linkUnique label D)
  obtain ⟨F,hF,hfields⟩ := toCheckedFlat_fields e n hs
    (fun r hr i hi => hn ▸ emitForest_childrenBounded label D r hr i hi) ps hps
  have sub (p : ForestPosition D) : e.rows.reverse[(forestNumber D p).val]'(by simp [hs,n]) =
      ⟨match (forestOccurrence D p).val.2 with | .node f _ => label f,
        p.children.map (fun q => (forestNumber D q).val)⟩ := by
    apply Option.some.inj
    have hr : (forestNumber D p).val < e.rows.reverse.length := by simp [hs,n]
    exact (List.getElem?_eq_getElem hr).symm.trans (emitForest_referenceRow label D p)
  have hfield (p : ForestPosition D) := hfields (forestNumber D p)
  refine ⟨F,(compileFlatSample_eq_checked label D).trans hF,⟨?_,?_⟩⟩
  · intro p
    have h := hfield p
    dsimp only at h
    rw [sub p] at h
    refine ⟨h.1,?_⟩
    apply List.map_injective_iff.mpr (@Fin.val_injective n)
    simpa only [List.map_map,Function.comp_def] using h.2.1
  · intro i p slot
    have hi := (hfields i).2.2
    rw [hi,hexact]
    rw [(emitForest_links_exact label D).2]
    change (∃ row, e.rows.reverse[(forestNumber D p).val]? = some row ∧
      (i.val,slot) ∈ row.children.zipIdx) ↔ _
    rw [show e.rows.reverse[(forestNumber D p).val]? = _ from emitForest_referenceRow label D p]
    constructor
    · rintro ⟨row,he,hm⟩
      cases Option.some.inj he
      exact hm
    · exact fun hm => ⟨_,rfl,hm⟩

end P10.Reconstruction
