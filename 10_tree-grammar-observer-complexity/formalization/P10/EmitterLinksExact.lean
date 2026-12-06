import P10.EmitterBlocks

namespace P10.Reconstruction

def ExactRawLinks (e : OccurrenceEmission) : Prop :=
  e.rows.length = e.next ∧
  ∀ l : RawParentLink, l ∈ e.links ↔
    ∃ row, e.rows.reverse[l.parent]? = some row ∧ (l.child,l.slot) ∈ row.children.zipIdx

theorem ExactRawLinks.push {e : OccurrenceEmission} (he : ExactRawLinks e) (f : Nat) (cs : List Nat) :
    ExactRawLinks (pushTreeRow e f cs) := by
  obtain ⟨hn,hl⟩ := he
  refine ⟨by simp [pushTreeRow,hn],?_⟩
  intro l
  simp only [pushTreeRow,List.reverse_cons,marks_fold_append,List.mem_append,List.mem_reverse]
  rw [hl]
  by_cases hp : l.parent = e.next
  · have none : e.rows.reverse[l.parent]? = none := by
      apply List.getElem?_eq_none
      simp [hp,hn]
    have newest : (e.rows.reverse ++ [⟨f,cs⟩])[l.parent]? = some ⟨f,cs⟩ := by
      rw [List.getElem?_append_right (by simp [hp,hn]),List.length_reverse,hp,hn,Nat.sub_self]
      rfl
    rw [none,newest]
    constructor
    · rintro (hm | ⟨row,hnone,_⟩)
      · obtain ⟨ij,hij,hi⟩ := List.mem_map.mp hm
        cases hi
        exact ⟨⟨f,cs⟩,rfl,hij⟩
      · contradiction
    · rintro ⟨row,hr,h⟩
      cases Option.some.inj hr
      exact Or.inl (List.mem_map.mpr ⟨(l.child,l.slot),h,by cases l; simp_all⟩)
  · have noNew : l ∉ (cs.zipIdx.map fun ij => ({child := ij.1,parent := e.next,slot := ij.2} : RawParentLink)) := by
      intro h
      obtain ⟨ij,_,rfl⟩ := List.mem_map.mp h
      exact hp rfl
    simp only [noNew,false_or]
    by_cases hb : l.parent < e.next
    · rw [List.getElem?_append_left (by simpa [hn] using hb)]
    · have hlt : e.next < l.parent := by omega
      have en : e.rows.reverse[l.parent]? = none := List.getElem?_eq_none (by simp; omega)
      have en' : (e.rows.reverse ++ [⟨f,cs⟩])[l.parent]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [en,en']

theorem emitBatch_links_exact (fs : List (OccurrenceEmission → OccurrenceEmission))
    (e : OccurrenceEmission) (he : ExactRawLinks e)
    (hf : ∀ f ∈ fs, ∀ s, ExactRawLinks s → ExactRawLinks (f s)) :
    ExactRawLinks (emitBatch fs e).1 := by
  induction fs generalizing e with
  | nil => exact he
  | cons f fs ih =>
    exact ih (f e) (hf f List.mem_cons_self e he) (fun g hg => hf g (List.mem_cons_of_mem _ hg))

theorem emitTerm_links_exact {S : Signature.{0}} (label : S.Symbol → Nat) (t : Term S)
    (e : OccurrenceEmission) (he : ExactRawLinks e) : ExactRawLinks (emitTerm label t e) := by
  induction t generalizing e with
  | node f cs ih =>
    rw [emitTerm]
    apply ExactRawLinks.push
    apply emitBatch_links_exact _ e he
    intro g hg s hs
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    exact ih j s hs

theorem emitForest_links_exact {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    ExactRawLinks (emitForest label D) := by
  apply emitBatch_links_exact _ OccurrenceEmission.empty
  · exact ⟨rfl,by simp [OccurrenceEmission.empty]⟩
  · intro f hf s hs
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact emitTerm_links_exact label t s hs

end P10.Reconstruction
