import P10.Distribution

namespace P10

def RTG.Deterministic {S : Signature} (g : RTG S Q) : Prop :=
  ∀ q q' f qs, g.rule q f qs → g.rule q' f qs → q = q'

def RTG.ResetFree {S : Signature} (g : RTG S Q) : Prop :=
  ∀ q f (qs qs' : Fin (S.arity f) → Q) (j : Fin (S.arity f)),
    g.rule q f qs → g.rule q f qs' →
    (∀ i, i ≠ j → qs i = qs' i) → qs j = qs' j

theorem RTG.derives_node_iff {S : Signature} (g : RTG S Q) (q : Q)
    (f : S.Symbol) (cs : Fin (S.arity f) → Term S) :
    g.Derives q (.node f cs) ↔
      ∃ qs, g.rule q f qs ∧ ∀ i, g.Derives (qs i) (cs i) := by
  constructor
  · intro h
    cases h with
    | node hr hc => exact ⟨_, hr, hc⟩
  · rintro ⟨_, hr, hc⟩
    exact .node hr hc

theorem RTG.unique_state {S : Signature} (g : RTG S Q)
    (hD : g.Deterministic) (t : Term S) :
    ∀ q q', g.Derives q t → g.Derives q' t → q = q' := by
  induction t with
  | node f cs ih =>
    intro q q' h h'
    obtain ⟨qs, hr, hd⟩ := (g.derives_node_iff q f cs).mp h
    obtain ⟨qs', hr', hd'⟩ := (g.derives_node_iff q' f cs).mp h'
    have he : qs = qs' := funext fun i => ih i _ _ (hd i) (hd' i)
    exact hD q q' f qs hr (he.symm ▸ hr')

theorem RTG.hole_role {S : Signature} (g : RTG S Q)
    (hD : g.Deterministic) (hR : g.ResetFree)
    (c : Context S) (t : Term S) (q : Q) (ht : g.Derives q (c.fill t)) :
    ∃ p, ∀ u, g.Derives q (c.fill u) ↔ g.Derives p u := by
  induction c generalizing q with
  | hole => exact ⟨q, fun _ => Iff.rfl⟩
  | step f j side c ih =>
    change g.Derives q (.node f (fun i => if hi : i = j then c.fill t else side i hi)) at ht
    obtain ⟨qs, hr, hd⟩ := (g.derives_node_iff q f _).mp ht
    have hj : g.Derives (qs j) (c.fill t) := by simpa using hd j
    obtain ⟨p, hp⟩ := ih (qs j) hj
    refine ⟨p, fun u => ⟨?_, ?_⟩⟩
    · intro hu
      obtain ⟨qs', hr', hd'⟩ := (g.derives_node_iff q f _).mp hu
      have hh : ∀ i, i ≠ j → qs i = qs' i := by
        intro i hi
        apply g.unique_state hD (side i hi)
        · simpa only [dif_neg hi] using hd i
        · simpa only [dif_neg hi] using hd' i
      have he := hR q f qs qs' j hr hr' hh
      have hchild : g.Derives (qs' j) (c.fill u) := by simpa using hd' j
      exact (hp u).mp (he.symm ▸ hchild)
    · intro hu
      apply RTG.Derives.node hr
      intro i
      by_cases hi : i = j
      · subst i
        simpa using (hp u).mpr hu
      · simpa only [dif_neg hi] using hd i

theorem RTG.role_lemma {S : Signature} (g : RTG S Q)
    (q0 : Q) (hstart : ∀ q, g.start q ↔ q = q0)
    (hD : g.Deterministic) (hR : g.ResetFree) (a : Algebra S A) :
    HSubstitutable a g.lang := by
  have hlang (t : Term S) : g.lang t ↔ g.Derives q0 t := by
    constructor
    · rintro ⟨q, hq, ht⟩
      exact ((hstart q).mp hq) ▸ ht
    · intro ht
      exact ⟨q0, (hstart q0).mpr rfl, ht⟩
  intro s t _ ⟨c, hs, ht⟩
  obtain ⟨p, hp⟩ := g.hole_role hD hR c s q0 ((hlang _).mp hs)
  have hsp := (hp s).mp ((hlang _).mp hs)
  have htp := (hp t).mp ((hlang _).mp ht)
  funext d
  apply propext
  change g.lang (d.fill s) ↔ g.lang (d.fill t)
  rw [hlang, hlang]
  constructor
  · intro hd
    obtain ⟨p', hd'⟩ := g.hole_role hD hR d s q0 hd
    have he := g.unique_state hD s _ _ hsp ((hd' s).mp hd)
    exact (hd' t).mpr (he ▸ htp)
  · intro hd
    obtain ⟨p', hd'⟩ := g.hole_role hD hR d t q0 hd
    have he := g.unique_state hD t _ _ htp ((hd' t).mp hd)
    exact (hd' s).mpr (he ▸ hsp)

def Substitutable {S : Signature} (L : Term S → Prop) : Prop :=
  ∀ s t, (∃ c, Distribution L s c ∧ Distribution L t c) →
    Distribution L s = Distribution L t

theorem RTG.role_lemma_untyped {S : Signature} (g : RTG S Q)
    (q0 : Q) (hstart : ∀ q, g.start q ↔ q = q0)
    (hD : g.Deterministic) (hR : g.ResetFree) :
    Substitutable g.lang := by
  let a : Algebra S Unit := ⟨fun _ _ => ()⟩
  intro s t h
  exact g.role_lemma q0 hstart hD hR a s t (Subsingleton.elim _ _) h

end P10
