import P10.RareSeparation
import P10.RareEvidence

namespace P10

noncomputable def preciseRareMacro {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) : MacroGrammar S (Fin (n+1)) :=
  open Classical in
  let m := rareMacro r seed good bad n
  { m with aux := m.aux.filter (fun p => ¬ ∃ i, p ∈ RareTemplates r seed good bad n i) }

theorem preciseRareMacro_mem {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (p : Template S (Fin (n+1))) :
    p ∈ (preciseRareMacro r seed good bad n).aux ↔
      p ∈ (rareMacro r seed good bad n).aux ∧ ¬ ∃ i, p ∈ RareTemplates r seed good bad n i := by
  classical
  simp [preciseRareMacro]

theorem preciseRareMacro_aux_nonvar {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    ∀ p ∈ (preciseRareMacro r seed good bad n).aux, ∃ f ps, p = Template.node f ps :=
  fun p hp => rareMacro_aux_nonvar r seed good bad n p ((preciseRareMacro_mem r seed good bad n p).mp hp).1

theorem Template.child_nodeSubterms_subset_proper {S : Signature.{0}} {X : Type}
    {t : Template S X} {f : S.Symbol} {ps : Fin (S.arity f) → Template S X}
    (hr : Template.node f ps ∈ t.nodeSubterms) (i : Fin (S.arity f)) :
    ∀ u, u ∈ (ps i).nodeSubterms → u ∈ t.properNodeSubterms := by
  cases t with
  | var x => simp [Template.nodeSubterms] at hr
  | node g cs =>
    simp only [Template.nodeSubterms, List.mem_cons,List.mem_flatten,List.mem_ofFn] at hr
    simp only [Template.properNodeSubterms,List.mem_flatten,List.mem_ofFn]
    intro u hu
    rcases hr with h | ⟨_,⟨j,rfl⟩,hj⟩
    · cases h
      exact ⟨_,⟨i,rfl⟩,hu⟩
    · exact ⟨_,⟨j,rfl⟩,Template.child_nodeSubterms_subset hj i u hu⟩

theorem preciseRareMacro_closed {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (htall : r.variantBudget good bad < seed.nodes) :
    (preciseRareMacro r seed good bad n).Closed := by
  let m := preciseRareMacro r seed good bad n
  intro q f ps hq j
  have hr : Template.node f ps ∈ (rareMacro r seed good bad n).aux := by
    cases q with
    | inl x =>
      apply (mem_rareMacro_aux r seed good bad n _).mpr
      exact ⟨x,.node f ps,hq,by simp [Template.nodeSubterms]⟩
    | inr p =>
      change p.val = .node f ps at hq
      exact hq ▸ ((preciseRareMacro_mem r seed good bad n p.val).mp p.property).1
  obtain ⟨i,root,hi,hr⟩ := (mem_rareMacro_aux r seed good bad n _).mp hr
  cases hj : ps j with
  | var x => exact ⟨.inl x,rfl⟩
  | node f' cs =>
    have hchild : (Template.node f' cs) ∈ root.properNodeSubterms :=
      Template.child_nodeSubterms_subset_proper hr j _ (by simp [hj,Template.nodeSubterms])
    have hnon : ¬ ∃ k, Template.node f' cs ∈ RareTemplates r seed good bad n k := by
      rintro ⟨k,hk⟩
      exact rareTemplates_no_proper r seed good bad n htall hk hi hchild
    have hmem : Template.node f' cs ∈ m.aux :=
      (preciseRareMacro_mem r seed good bad n _).mpr
        ⟨(mem_rareMacro_aux r seed good bad n _).mpr
          ⟨i,root,hi,Template.proper_subset_nodeSubterms hchild⟩,hnon⟩
    exact ⟨.inr ⟨_,hmem⟩,rfl⟩

theorem preciseRareMacro_deterministic {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) :
    (preciseRareMacro r seed good bad n).compile.Deterministic := by
  let m := preciseRareMacro r seed good bad n
  apply m.compile_deterministic
  intro q q' f ps h h'
  cases q with
  | inl x =>
    cases q' with
    | inl y => exact congrArg Sum.inl (rareTemplates_unique_level r seed good bad n h h')
    | inr p =>
      change p.val = Template.node f ps at h'
      exact False.elim (((preciseRareMacro_mem r seed good bad n p.val).mp p.property).2
        ⟨x,h'.symm ▸ h⟩)
  | inr p =>
    cases q' with
    | inl y =>
      change p.val = Template.node f ps at h
      exact False.elim (((preciseRareMacro_mem r seed good bad n p.val).mp p.property).2
        ⟨y,h.symm ▸ h'⟩)
    | inr p' => exact congrArg Sum.inr (Subtype.ext (h.trans h'.symm))

theorem preciseRareMacro_language {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (htall : r.variantBudget good bad < seed.nodes) :
    (preciseRareMacro r seed good bad n).compile.lang = r.level seed good bad n := by
  let m := preciseRareMacro r seed good bad n
  have he : m.Equations (fun i => r.level seed good bad i.val) :=
    rareMacro_equations r seed good bad n
  rw [m.compile_initial_language he (preciseRareMacro_aux_nonvar r seed good bad n)
    (preciseRareMacro_closed r seed good bad n htall)]
  funext t
  apply propext
  constructor
  · rintro ⟨i,hi,ht⟩
    change i.val = n at hi
    simpa [hi] using ht
  · intro ht
    exact ⟨⟨n,by omega⟩,rfl,ht⟩

theorem Rooted2.level_substitutable_tall_seed {S : Signature.{0}} (r : Rooted2 S)
    (seed good bad : Term S) (n : Nat) (htall : r.variantBudget good bad < seed.nodes) :
    Substitutable (r.level seed good bad n) := by
  let m := preciseRareMacro r seed good bad n
  rw [← preciseRareMacro_language r seed good bad n htall]
  apply m.compile.role_lemma_untyped (.inl ⟨n,by omega⟩)
  · intro q
    cases q with
    | inr p => simp [MacroGrammar.compile]
    | inl x =>
      change x.val = n ↔ Sum.inl x = (.inl (⟨n,by omega⟩ : Fin (n+1)) : m.State)
      constructor
      · exact fun h => congrArg Sum.inl (Fin.ext h)
      · intro h; cases h; rfl
  · exact preciseRareMacro_deterministic r seed good bad n
  · exact rareMacro_resetFree_with_aux r seed good bad n _ (preciseRareMacro_aux_nonvar r seed good bad n)

end P10
