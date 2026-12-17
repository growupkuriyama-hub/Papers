import P10.ParentPatch

namespace P10.Reconstruction

/-- All new patches concern addresses in the newly allocated block. -/
def LinkFrame (base out : OccurrenceEmission) : Prop :=
  base.next ≤ out.next ∧ ∃ delta : List RawParentLink,
    out.links = delta ++ base.links ∧ (delta.map RawParentLink.child).Nodup ∧
    ∀ l ∈ delta, base.next ≤ l.child ∧ l.child < l.parent ∧ l.parent < out.next

theorem LinkFrame.refl (e : OccurrenceEmission) : LinkFrame e e :=
  ⟨le_rfl,[],rfl,by simp,by simp⟩

theorem LinkFrame.trans {a b c : OccurrenceEmission}
    (ab : LinkFrame a b) (bc : LinkFrame b c) : LinkFrame a c := by
  obtain ⟨hn,x,hx,hxu,hxb⟩ := ab
  obtain ⟨hm,y,hy,hyu,hyb⟩ := bc
  refine ⟨hn.trans hm,y++x,by rw [hy,hx,List.append_assoc],?_,?_⟩
  · rw [List.map_append,List.nodup_append]
    refine ⟨hyu,hxu,?_⟩
    intro v hv hv'
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hv'
    have h₁ := hyb l hl
    have h₂ := hxb k hk
    omega
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨h1,h2,h3⟩ := hyb l hl
      exact ⟨hn.trans h1,h2,h3⟩
    · obtain ⟨h1,h2,h3⟩ := hxb l hl
      exact ⟨h1,h2,h3.trans_le hm⟩

theorem LinkFrame.root_fresh {a b : OccurrenceEmission} (h : LinkFrame a b) :
    ∃ delta : List RawParentLink, b.links = delta ++ a.links ∧
      (b.next - 1) ∉ delta.map RawParentLink.child := by
  obtain ⟨_,d,hd,_,hb⟩ := h
  refine ⟨d,hd,?_⟩
  intro hm
  obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
  have hh := hb l hl
  omega

theorem marks_fold_append (xs : List (Nat × Nat)) (p : Nat) (ls : List RawParentLink) :
    xs.foldl (fun acc ij => ⟨ij.1,p,ij.2⟩ :: acc) ls =
      (xs.map (fun ij => ({child := ij.1,parent := p,slot := ij.2} : RawParentLink))).reverse ++ ls := by
  induction xs generalizing ls with
  | nil => simp
  | cons ij rest ih => simp [ih,List.reverse_cons,List.append_assoc]

/-- Batch roots lie within their allocated blocks and are not yet children
of any new parent. The latter input to the final push is crucial. -/
theorem emitBatch_fresh (fs : List (OccurrenceEmission → OccurrenceEmission))
    (e : OccurrenceEmission) (hf : ∀ f ∈ fs, ∀ s : OccurrenceEmission,
      s.next < (f s).next ∧ LinkFrame s (f s)) :
    let out := emitBatch fs e
    e.next ≤ out.1.next ∧ ∃ delta : List RawParentLink,
      out.1.links = delta ++ e.links ∧ (delta.map RawParentLink.child).Nodup ∧
      (∀ l ∈ delta, e.next ≤ l.child ∧ l.child < l.parent ∧ l.parent < out.1.next) ∧
      out.2.Nodup ∧ (∀ i ∈ out.2, e.next ≤ i ∧ i < out.1.next) ∧
      (∀ i ∈ out.2, i ∉ delta.map RawParentLink.child) := by
  induction fs generalizing e with
  | nil =>
    exact ⟨le_rfl,[],rfl,by simp,by simp [emitBatch],by simp [emitBatch],by simp [emitBatch],by simp [emitBatch]⟩
  | cons f fs ih =>
    obtain ⟨hstep,hframe⟩ := hf f List.mem_cons_self e
    obtain ⟨_,x,hx,hxn,hxb⟩ := hframe
    obtain ⟨hn,y,hy,hyn,hyb,hroots,hwithin,hdisj⟩ := ih (f e)
      (fun g hm => hf g (List.mem_cons_of_mem _ hm))
    simp only [emitBatch]
    refine ⟨hstep.le.trans hn,y++x,by rw [hy,hx,List.append_assoc],?_,?_,?_,?_,?_⟩
    · rw [List.map_append,List.nodup_append]
      refine ⟨hyn,hxn,?_⟩
      intro v hv hv'
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      obtain ⟨k,hk,he⟩ := List.mem_map.mp hv'
      have h₁ := hyb l hl
      have h₂ := hxb k hk
      omega
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨h1,h2,h3⟩ := hyb l hl
        exact ⟨hstep.le.trans h1,h2,h3⟩
      · obtain ⟨h1,h2,h3⟩ := hxb l hl
        exact ⟨h1,h2,h3.trans_le hn⟩
    · rw [List.nodup_cons]
      refine ⟨?_,hroots⟩
      intro h
      have := (hwithin _ h).1
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with he | he
      · subst i
        exact ⟨by omega,(show (f e).next - 1 < (f e).next by omega).trans_le hn⟩
      · exact ⟨hstep.le.trans (hwithin _ he).1,(hwithin _ he).2⟩
    · intro i hi hv
      rw [List.map_append,List.mem_append] at hv
      rcases List.mem_cons.mp hi with hi | hi
      · rcases hv with hv | hv
        · obtain ⟨l,hl,he⟩ := List.mem_map.mp hv
          have := hyb l hl
          omega
        · obtain ⟨l,hl,he⟩ := List.mem_map.mp hv
          have := hxb l hl
          omega
      · rcases hv with hv | hv
        · exact hdisj i hi hv
        · obtain ⟨l,hl,he⟩ := List.mem_map.mp hv
          have := hxb l hl
          have := hwithin i hi
          omega


theorem pushTreeRow_frame {a b : OccurrenceEmission} (f : Nat) (cs : List Nat)
    (delta : List RawParentLink)
    (hnext : a.next ≤ b.next) (he : b.links = delta ++ a.links)
    (hdup : (delta.map RawParentLink.child).Nodup)
    (hbound : ∀ l ∈ delta, a.next ≤ l.child ∧ l.child < l.parent ∧ l.parent < b.next)
    (hcs : cs.Nodup) (hscoped : ∀ i ∈ cs, a.next ≤ i ∧ i < b.next)
    (hdisj : ∀ i ∈ cs, i ∉ delta.map RawParentLink.child) :
    LinkFrame a (pushTreeRow b f cs) := by
  let new := (cs.zipIdx.map fun ij => ({child := ij.1,parent := b.next,slot := ij.2} : RawParentLink)).reverse
  have hc : new.map RawParentLink.child = cs.reverse := by
    simp [new,List.map_reverse,List.map_map,Function.comp_def,List.zipIdx_map_fst]
  have hnew (l : RawParentLink) (hl : l ∈ new) :
      a.next ≤ l.child ∧ l.child < l.parent ∧ l.parent < b.next+1 := by
    simp only [new,List.mem_reverse] at hl
    obtain ⟨ij,hij,rfl⟩ := List.mem_map.mp hl
    have hmem : ij.1 ∈ cs := by
      rw [← List.zipIdx_map_fst 0 cs]
      exact List.mem_map.mpr ⟨ij,hij,rfl⟩
    obtain ⟨h1,h2⟩ := hscoped _ hmem
    exact ⟨h1,h2,Nat.lt_succ_self _⟩
  refine ⟨hnext.trans (Nat.le_succ _),new ++ delta,?_,?_,?_⟩
  · unfold pushTreeRow
    simp only [marks_fold_append,he]
    rw [List.append_assoc]
  · rw [List.map_append,hc,List.nodup_append]
    exact ⟨List.nodup_reverse.mpr hcs,hdup,
      fun i hi => hdisj i (List.mem_reverse.mp hi)⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact hnew l hl
    · obtain ⟨h1,h2,h3⟩ := hbound l hl
      exact ⟨h1,h2,h3.trans (Nat.lt_succ_self _)⟩

theorem emitTerm_frame {S : Signature.{0}} (label : S.Symbol → Nat)
    (t : Term S) (e : OccurrenceEmission) : LinkFrame e (emitTerm label t e) := by
  induction t generalizing e with
  | node f cs ih =>
    rw [emitTerm]
    obtain ⟨hx,d,hd,hu,hb,hn,hb',hg⟩ :=
      emitBatch_fresh (List.ofFn (fun i => emitTerm label (cs i))) e (by
        intro fn hf s
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
        exact ⟨by rw [(emitTerm_meter label (cs j) s).1]
                  exact Nat.lt_add_of_pos_right (cs j).nodes_pos,ih j s⟩)
    exact pushTreeRow_frame _ _ d hx hd hu hb hn hb' hg

theorem emitForest_linkUnique {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    ((emitForest label D).links.map RawParentLink.child).Nodup := by
  obtain ⟨_,d,hd,hu,_⟩ := emitBatch_fresh (D.map (emitTerm label)) OccurrenceEmission.empty (by
    intro f hf s
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨by rw [(emitTerm_meter label t s).1]
              exact Nat.lt_add_of_pos_right t.nodes_pos,emitTerm_frame label t s⟩)
  unfold emitForest
  rw [hd]
  simpa [OccurrenceEmission.empty] using hu

theorem emitForest_parents_exact {S : Signature.{0}} (label : S.Symbol → Nat) (D : List (Term S)) :
    let e := emitForest label D
    ∃ vs : Vector (Option (Fin e.next × Nat)) e.next, rawParents e e.next = some vs ∧
      ∀ (i j : Fin e.next) slot, regRead vs i = some (j,slot) ↔ ⟨i.val,j.val,slot⟩ ∈ e.links :=
  rawParents_exact _ rfl (emitForest_ordered label D) (emitForest_linkUnique label D)

end P10.Reconstruction
