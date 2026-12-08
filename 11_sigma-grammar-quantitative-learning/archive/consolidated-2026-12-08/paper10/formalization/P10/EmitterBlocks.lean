import P10.PositionFrames

namespace P10.Reconstruction

def RowPrefix (a b : OccurrenceEmission) : Prop :=
  ∃ tail, b.rows.reverse = a.rows.reverse ++ tail

theorem RowPrefix.refl (a : OccurrenceEmission) : RowPrefix a a := ⟨[],by simp⟩

theorem RowPrefix.trans {a b c : OccurrenceEmission} (ab : RowPrefix a b)
    (bc : RowPrefix b c) : RowPrefix a c := by
  obtain ⟨x,hx⟩ := ab
  obtain ⟨y,hy⟩ := bc
  exact ⟨x++y,by rw [hy,hx,List.append_assoc]⟩

theorem RowPrefix.get {a b : OccurrenceEmission} (h : RowPrefix a b)
    (i : Nat) (hi : i < a.rows.length) : b.rows.reverse[i]? = a.rows.reverse[i]? := by
  obtain ⟨x,hx⟩ := h
  rw [hx,List.getElem?_append_left (by simpa using hi)]

theorem pushTreeRow_prefix (e : OccurrenceEmission) (f : Nat) (cs : List Nat) :
    RowPrefix e (pushTreeRow e f cs) := by
  exact ⟨[⟨f,cs⟩],by simp [pushTreeRow]⟩

theorem emitBatch_prefix (fs : List (OccurrenceEmission → OccurrenceEmission))
    (e : OccurrenceEmission) (h : ∀ f ∈ fs, ∀ s, RowPrefix s (f s)) :
    RowPrefix e (emitBatch fs e).1 := by
  induction fs generalizing e with
  | nil => exact RowPrefix.refl e
  | cons f fs ih =>
    exact (h f List.mem_cons_self e).trans
      (ih (f e) (fun g hg => h g (List.mem_cons_of_mem _ hg)))

theorem emitTerm_prefix {S : Signature.{0}} (label : S.Symbol → Nat) (t : Term S)
    (e : OccurrenceEmission) : RowPrefix e (emitTerm label t e) := by
  induction t generalizing e with
  | node f cs ih =>
    rw [emitTerm]
    apply RowPrefix.trans (b := (emitBatch (List.ofFn (fun i => emitTerm label (cs i))) e).1)
    · apply emitBatch_prefix
      intro g hg s
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      exact ih i s
    · exact pushTreeRow_prefix _ _ _

theorem emitBatch_locate {X : Type} (run : X → OccurrenceEmission → OccurrenceEmission)
    (size : X → Nat) (xs : List X)
    (h : ∀ x ∈ xs, ∀ e, (run x e).next = e.next+size x ∧
      (run x e).rows.length = e.rows.length+size x ∧ RowPrefix e (run x e))
    (e : OccurrenceEmission) (he : e.rows.length = e.next)
    (i : Nat) (hi : i < xs.length) :
    ∃ entry : OccurrenceEmission, entry.next = e.next + ((xs.take i).map size).sum ∧
      entry.rows.length = entry.next ∧
      RowPrefix (run xs[i] entry) (emitBatch (xs.map run) e).1 := by
  induction xs generalizing e i with
  | nil => simp at hi
  | cons x tail ih =>
    obtain ⟨hn,hr,_⟩ := h x List.mem_cons_self e
    cases i with
    | zero =>
      refine ⟨e,by simp,he,?_⟩
      exact emitBatch_prefix _ (run x e) (by
        intro f hf s
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
        exact (h y (List.mem_cons_of_mem _ hy) s).2.2)
    | succ i =>
      obtain ⟨s,hs,hss,hpre⟩ := ih
        (fun y hym r => h y (List.mem_cons_of_mem _ hym) r)
        (run x e) (hr.trans (by rw [he,hn])) i (by simpa using hi)
      exact ⟨s,by simpa [hn,Nat.add_assoc] using hs,hss,hpre⟩

theorem emitTerm_locate {S : Signature.{0}} (label : S.Symbol → Nat)
    (D : List (Term S)) (e : OccurrenceEmission) (he : e.rows.length = e.next)
    (i : Nat) (hi : i < D.length) :
    ∃ entry : OccurrenceEmission, entry.next = e.next + ((D.take i).map Term.nodes).sum ∧
      entry.rows.length = entry.next ∧
      RowPrefix (emitTerm label D[i] entry) (emitBatch (D.map (emitTerm label)) e).1 :=
  emitBatch_locate (emitTerm label) Term.nodes D (fun t _ s =>
    ⟨(emitTerm_meter label t s).1,(emitTerm_meter label t s).2.1,emitTerm_prefix label t s⟩) e he i hi

end P10.Reconstruction
