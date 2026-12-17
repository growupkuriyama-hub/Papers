import P10.Pumping
import Mathlib.Data.Finset.Dedup

namespace P10

def RTG.TypedMinimal {S : Signature} (g : RTG S Q) (a : Algebra S A)
    (q : Q) (t : Term S) : Prop :=
  ∀ u, g.Derives q u → u.eval a = t.eval a → t.nodes ≤ u.nodes

theorem RTG.TypedMinimal.descend {S : Signature} {g : RTG S Q} {a : Algebra S A}
    {q p : Q} {c : Context S} {t : Term S}
    (hmin : g.TypedMinimal a q (c.fill t)) (hctx : g.ContextDerives q c p) :
    g.TypedMinimal a p t := by
  intro u hu hev
  have h := hmin (c.fill u) (hctx.plug hu) (c.fill_preserves_type a hev)
  simp only [Context.nodes_fill] at h
  omega

theorem RTG.ContextDerives.compose {S : Signature} {g : RTG S Q}
    {q p r : Q} {c d : Context S}
    (hc : g.ContextDerives q c p) (hd : g.ContextDerives p d r) :
    g.ContextDerives q (c.compose d) r := by
  induction hc with
  | hole => exact hd
  | step hr hs _ ih => exact .step hr hs (ih hd)

theorem Context.step_fill_child {S : Signature} (f : S.Symbol)
    (cs : Fin (S.arity f) → Term S) (j : Fin (S.arity f)) (d : Context S)
    (t : Term S) (he : d.fill t = cs j) :
    (Context.step f j (fun i _ => cs i) d).fill t = .node f cs := by
  simp only [Context.fill]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simpa using he
  · simp [hi]

-- Each constructor follows one branch of a single derivation. Other
-- children still carry derivations, so every focus can be plugged back.
inductive RTG.Path {S : Signature} (g : RTG S Q) (a : Algebra S A) :
    Q → Term S → List (Q × A) → Prop
  | root {q t} (h : g.Derives q t) : Path g a q t [(q, t.eval a)]
  | step {q f qs cs l} (j : Fin (S.arity f)) (hr : g.rule q f qs)
      (hc : ∀ i, g.Derives (qs i) (cs i))
      (hp : Path g a (qs j) (cs j) l) :
      Path g a q (.node f cs) ((q, (.node f cs : Term S).eval a) :: l)

theorem RTG.Path.focus {S : Signature} {g : RTG S Q} {a : Algebra S A}
    {q : Q} {t : Term S} {l : List (Q × A)} (hp : g.Path a q t l)
    {p : Q × A} (hm : p ∈ l) :
    ∃ (c : Context S) (u : Term S), t = c.fill u ∧ g.ContextDerives q c p.1 ∧
      g.Derives p.1 u ∧ u.eval a = p.2 := by
  induction hp with
  | root h =>
    have he := List.mem_singleton.mp hm
    subst p
    exact ⟨.hole, _, rfl, .hole _, h, rfl⟩
  | step j hr hc hp ih =>
    rcases List.mem_cons.mp hm with he | he
    · subst p
      exact ⟨.hole, _, rfl, .hole _, .node hr hc, rfl⟩
    · obtain ⟨c, u, ht, hd, hu, ha⟩ := ih he
      exact ⟨.step _ j (fun i _ => _) c, u, (Context.step_fill_child _ _ _ _ _ ht.symm).symm,
        .step hr (fun i _ => hc i) hd, hu, ha⟩

theorem RTG.Path.nodup_of_typedMinimal {S : Signature} {g : RTG S Q} {a : Algebra S A}
    {q : Q} {t : Term S} {l : List (Q × A)} (hp : g.Path a q t l)
    (hmin : g.TypedMinimal a q t) : l.Nodup := by
  induction hp with
  | root h => simp
  | @step q f qs cs l j hr hc hp ih =>
    let c : Context S := .step f j (fun i _ => cs i) .hole
    have hdc : g.ContextDerives q c (qs j) := .step hr (fun i _ => hc i) (.hole _)
    have hfill : c.fill (cs j) = .node f cs := Context.step_fill_child _ _ _ _ _ rfl
    have hsub : g.TypedMinimal a (qs j) (cs j) :=
      RTG.TypedMinimal.descend (hfill.symm ▸ hmin) hdc
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hsub⟩
    intro hmem
    obtain ⟨d,u,hu,hd,ht,he⟩ := hp.focus hmem
    let k : Context S := c.compose d
    have hk : g.ContextDerives q k q := hdc.compose hd
    have hku : k.fill u = .node f cs := by
      dsimp only [k]
      rw [Context.fill_compose, ← hu, hfill]
    have hnon : k ≠ .hole := by simp [k, c, Context.compose]
    exact g.no_repeat_typed_pair a (.hole q) hk hnon ht
      (by rw [hku, he]) (by simpa [Context.fill, hku] using hmin)

noncomputable def RTG.realizedPairs {S : Signature} (g : RTG S Q) (a : Algebra S A)
    [Fintype Q] [Fintype A] : Finset (Q × A) :=
  open Classical in Finset.univ.filter fun p => g.realizes a p.1 p.2

theorem RTG.mem_realizedPairs {S : Signature} (g : RTG S Q) (a : Algebra S A)
    [Fintype Q] [Fintype A] (p : Q × A) :
    p ∈ g.realizedPairs a ↔ g.realizes a p.1 p.2 := by
  classical
  simp [realizedPairs]

theorem RTG.Path.length_le_realizedPairs {S : Signature} {g : RTG S Q} {a : Algebra S A}
    [Fintype Q] [Fintype A] {q : Q} {t : Term S} {l : List (Q × A)}
    (hp : g.Path a q t l) (hmin : g.TypedMinimal a q t) :
    l.length ≤ (g.realizedPairs a).card := by
  classical
  have hsub : l.toFinset ⊆ g.realizedPairs a := by
    intro p hm
    obtain ⟨_,u,_,_,hu,he⟩ := hp.focus (List.mem_toFinset.mp hm)
    exact (g.mem_realizedPairs a p).mpr ⟨u,hu,he⟩
  have hn := hp.nodup_of_typedMinimal hmin
  simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_card hsub

private theorem maxFold_eq_zero_or_mem (l : List Nat) :
    l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons x xs ih =>
    change max x (xs.foldr max 0) = 0 ∨ max x (xs.foldr max 0) ∈ x :: xs
    rcases le_total x (xs.foldr max 0) with h | h
    · rw [max_eq_right h]
      exact ih.imp id (List.mem_cons_of_mem _)
    · exact .inr (by rw [max_eq_left h]; exact List.mem_cons_self)

theorem RTG.path_of_height {S : Signature} {g : RTG S Q} (a : Algebra S A)
    {q : Q} {t : Term S} (h : g.Derives q t) :
    ∃ l, g.Path a q t l ∧ l.length = t.height := by
  induction h with
  | @node q f qs cs hr hc ih =>
    rcases maxFold_eq_zero_or_mem (List.ofFn fun j => (cs j).height) with hz | hm
    · refine ⟨[_], .root (.node hr hc), ?_⟩
      simp [Term.height, hz]
    · obtain ⟨j, he⟩ := List.mem_ofFn.mp hm
      obtain ⟨l, hp, hl⟩ := ih j
      refine ⟨_ :: l, .step j hr hc hp, ?_⟩
      simp only [List.length_cons, Term.height, ← he, hl]
      omega

theorem RTG.height_le_realizedPairs {S : Signature} {g : RTG S Q}
    {a : Algebra S A} [Fintype Q] [Fintype A] {q : Q} {t : Term S}
    (h : g.Derives q t) (hmin : g.TypedMinimal a q t) :
    t.height ≤ (g.realizedPairs a).card := by
  obtain ⟨l, hp, hl⟩ := g.path_of_height a h
  exact hl ▸ hp.length_le_realizedPairs hmin

end P10
