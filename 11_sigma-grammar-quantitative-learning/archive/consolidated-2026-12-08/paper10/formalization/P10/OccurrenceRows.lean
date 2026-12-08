import P10.ReconFinite
import P10.RareBudget

namespace P10.Reconstruction

def occurrenceRows {S : Signature.{0}} : Term S → List (Context S × Term S)
  | .node f cs => (.hole,.node f cs) ::
      (List.ofFn fun i => (occurrenceRows (cs i)).map fun p =>
        (.step f i (fun j _ => cs j) p.1,p.2)).flatten

theorem occurrenceRows_length {S : Signature.{0}} (t : Term S) :
    (occurrenceRows t).length = t.nodes := by
  induction t with
  | node f cs ih =>
    simp [occurrenceRows,Term.nodes,List.map_ofFn,Function.comp_def,ih,Nat.add_comm]

theorem occurrenceRows_sound {S : Signature.{0}} (root t : Term S) (c : Context S)
    (h : (c,t) ∈ occurrenceRows root) : c.fill t = root := by
  induction root generalizing t c with
  | node f cs ih =>
    simp only [occurrenceRows,List.mem_cons,List.mem_flatten,List.mem_ofFn] at h
    rcases h with he | ⟨l,⟨i,rfl⟩,hl⟩
    · have hc := congrArg Prod.fst he
      have ht := congrArg Prod.snd he
      dsimp at hc ht
      subst c t
      rfl
    · obtain ⟨⟨d,u⟩,hp,he⟩ := List.mem_map.mp hl
      have hc := congrArg Prod.fst he
      have ht := congrArg Prod.snd he
      dsimp at hc ht
      subst c t
      exact Context.step_fill_child f cs i d u (ih i u d hp)

theorem occurrenceRows_complete {S : Signature.{0}} (t : Term S) (c : Context S) :
    (c,t) ∈ occurrenceRows (c.fill t) := by
  induction c with
  | hole =>
    cases t
    exact List.mem_cons_self
  | step f j side d ih =>
    let cs : Fin (S.arity f) → Term S := fun i =>
      if h : i = j then d.fill t else side i h
    change (.step f j side d,t) ∈ occurrenceRows (.node f cs)
    apply List.mem_cons_of_mem
    apply List.mem_flatten.mpr
    let L := (occurrenceRows (cs j)).map (fun p => (Context.step f j (fun i _ => cs i) p.1,p.2))
    refine ⟨L,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    apply List.mem_map.mpr
    refine ⟨(d,t),by simpa [cs] using ih,?_⟩
    have hside : (fun (i : Fin (S.arity f)) (_ : i ≠ j) => cs i) = side := by
      funext i hi
      simp [cs,hi]
    simp only [hside]

def sampleRows {S : Signature.{0}} (D : List (Term S)) : List (Context S × Term S) :=
  D.flatMap occurrenceRows

theorem sampleRows_length {S : Signature.{0}} (D : List (Term S)) :
    (sampleRows D).length = (D.map Term.nodes).sum := by
  simp [sampleRows,List.length_flatMap,occurrenceRows_length,Function.comp_def]

theorem mem_sampleRows {S : Signature.{0}} (D : List (Term S)) (t : Term S) (c : Context S) :
    (c,t) ∈ sampleRows D ↔ c.fill t ∈ D := by
  rw [sampleRows,List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,hm⟩
    exact (occurrenceRows_sound u t c hm).symm ▸ hu
  · exact fun h => ⟨_,h,occurrenceRows_complete t c⟩

theorem step_iff_sampleRows {S : Signature.{0}} (a : Algebra S A) (D : List (Term S))
    (t u : Subterms (fun x => x ∈ D)) :
    Step a (fun x => x ∈ D) t u ↔
      t.val.eval a = u.val.eval a ∧ ∃ c, (c,t.val) ∈ sampleRows D ∧ (c,u.val) ∈ sampleRows D := by
  simp only [Step,mem_sampleRows]; rfl


def representedRule {S : Signature.{0}} (a : Algebra S A) (D : Set (Term S)) :
    Subterms D → (grammar a D).Rules
  | ⟨.node f cs,h⟩ =>
    ⟨(cls a ⟨.node f cs,h⟩,⟨f,fun i => cls a ⟨cs i,supported_child h i⟩⟩),
      ⟨cs,h,rfl,fun _ => rfl⟩⟩

theorem grammar_ruleCount_le_sampleRows {S : Signature.{0}} (a : Algebra S A)
    (D : List (Term S)) :
    (grammar a (fun x => x ∈ D)).ruleCount ≤ (D.map Term.nodes).sum := by
  classical
  let W := (sampleRows D).toFinset
  let F : W → (grammar a (fun x => x ∈ D)).Rules := fun z =>
    representedRule a _ ⟨z.val.2,⟨z.val.1,
      (mem_sampleRows D _ _).mp (List.mem_toFinset.mp z.property)⟩⟩
  have hs : Function.Surjective F := by
    rintro ⟨⟨q,⟨f,qs⟩⟩,hr⟩
    obtain ⟨cs,hc,hq,hs⟩ := hr
    obtain ⟨c,hc'⟩ := hc
    refine ⟨⟨(c,.node f cs),List.mem_toFinset.mpr ((mem_sampleRows D _ _).mpr hc')⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hq.symm
    · exact congrArg (fun v => (⟨f,v⟩ : Σ f : S.Symbol, Fin (S.arity f) → State a (fun x => x ∈ D)))
        (funext hs).symm
  have h := Nat.card_le_card_of_surjective F hs
  have hW : Nat.card W = W.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hW] at h
  exact h.trans (by rw [←sampleRows_length D]; exact List.toFinset_card_le _)

end P10.Reconstruction
