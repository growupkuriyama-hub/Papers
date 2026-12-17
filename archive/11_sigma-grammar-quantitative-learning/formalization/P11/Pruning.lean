import P11.CharacteristicBound

namespace P11.Grammar
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S} {N : S → Type n}
variable (G : Grammar h N obs)

abbrev Keep (keep : Sigma N → Prop) (i : S) := {X : N i // keep ⟨i, X⟩}

def keepRule (keep : Sigma N → Prop) (r : Rule h N)
    (hl : keep ⟨r.op.out, r.lhs⟩) (hs : ∀ j, keep ⟨r.op.arg j, r.rhs j⟩) :
    Rule h (Keep keep) where
  op := r.op
  lhs := ⟨r.lhs, hl⟩
  rhs := fun j => ⟨r.rhs j, hs j⟩

def restrict (keep : Sigma N → Prop) : Grammar h (Keep keep) obs where
  rules := {q | ∃ r ∈ G.rules, ∃ hl hs, q = keepRule keep r hl hs}
  initial := {X | X.val ∈ G.initial}

variable {G} {keep : Sigma N → Prop}

theorem erase_derivation {i : S} {X : Keep keep i} {x : O i}
    (d : (G.restrict keep).Derives i X x) : G.Derives i X.val x := by
  induction d with
  | step q hq xs _ ih =>
    obtain ⟨r, hr, hl, hs, rfl⟩ := hq
    exact .step r hr xs ih

/-- In a productive-prune step, the test only has to propagate along
    children in a successful finite derivation. -/
def KeepsChildren (G : Grammar h N obs) (keep : Sigma N → Prop) : Prop :=
  ∀ (r : Rule h N), r ∈ G.rules → keep ⟨r.op.out, r.lhs⟩ →
    ∀ xs : (j : Fin r.op.arity) → O (r.op.arg j),
      (∀ j, G.Derives _ (r.rhs j) (xs j)) → ∀ j, keep ⟨r.op.arg j, r.rhs j⟩

theorem keep_derivation (hc : G.KeepsChildren keep) {i : S} {X : N i} {x : O i}
    (d : G.Derives i X x) (hx : keep ⟨i, X⟩) :
    (G.restrict keep).Derives i ⟨X, hx⟩ x := by
  induction d with
  | step r hr xs ds ih =>
    let hs := hc r hr hx xs ds
    exact Derives.step (G := G.restrict keep) (keepRule keep r hx hs)
      ⟨r, hr, hx, hs, rfl⟩ xs (fun j => ih j (hs j))

theorem restrict_lang (hc : G.KeepsChildren keep)
    (hi : ∀ (X : N obs), X ∈ G.initial → ∀ x, G.Derives obs X x → keep ⟨obs, X⟩) :
    (G.restrict keep).lang = G.lang := by
  ext x
  constructor
  · rintro ⟨X, hX, d⟩
    exact ⟨X.val, hX, erase_derivation d⟩
  · rintro ⟨X, hX, d⟩
    exact ⟨⟨X, hi X hX x d⟩, hX, keep_derivation hc d _⟩

theorem restrict_rule_origin {q : Rule h (Keep keep)} (hq : q ∈ (G.restrict keep).rules) :
    ∃ r ∈ G.rules, q.op = r.op := by
  obtain ⟨r, hr, hl, hs, rfl⟩ := hq
  exact ⟨r, hr, rfl⟩

theorem restrict_rules_finite (hf : G.rules.Finite) :
    (G.restrict keep).rules.Finite := by
  classical
  let R := {r : Rule h N // r ∈ G.rules ∧ keep ⟨r.op.out, r.lhs⟩ ∧
      ∀ j, keep ⟨r.op.arg j, r.rhs j⟩}
  have hfin : {r : Rule h N | r ∈ G.rules ∧ keep ⟨r.op.out, r.lhs⟩ ∧
      ∀ j, keep ⟨r.op.arg j, r.rhs j⟩}.Finite := hf.subset (fun _ hr => hr.1)
  letI : Finite R := hfin
  let lift : R → Rule h (Keep keep) := fun r =>
    keepRule keep r.val r.property.2.1 r.property.2.2
  refine (Set.finite_range lift).subset ?_
  rintro q ⟨r, hr, hl, hs, rfl⟩
  exact ⟨⟨r, hr, hl, hs⟩, rfl⟩

def Coherent.restrict (Q : G.Coherent) (keep : Sigma N → Prop) : (G.restrict keep).Coherent where
  label := fun a => Q.label ⟨a.1, a.2.val⟩
  ruleType := by
    rintro q ⟨r, hr, hl, hs, rfl⟩
    exact Q.ruleType r hr

abbrev Productive (G : Grammar h N obs) (a : Sigma N) : Prop :=
  ∃ x, G.Derives a.1 a.2 x

theorem productives_keep_children : G.KeepsChildren G.Productive := by
  intro _ _ _ xs ds j
  exact ⟨xs j, ds j⟩

theorem productives_lang : (G.restrict G.Productive).lang = G.lang :=
  restrict_lang productives_keep_children (fun _ _ x dx => ⟨x, dx⟩)

theorem productive_restriction (a : Sigma (Keep G.Productive)) :
    (G.restrict G.Productive).Productive a := by
  obtain ⟨x, dx⟩ := a.2.property
  exact ⟨x, keep_derivation productives_keep_children dx a.2.property⟩

abbrev Reachable (G : Grammar h N obs) (a : Sigma N) : Prop :=
  Nonempty (G.Trace a)

theorem reach_keeps_rule (r : Rule h N) (hr : r ∈ G.rules) (hp : G.Reachable ⟨r.op.out, r.lhs⟩) :
    ∀ j, G.Reachable ⟨r.op.arg j, r.rhs j⟩ :=
  fun j => hp.elim (fun p => ⟨.child r hr j p⟩)

theorem reach_keep_children : G.KeepsChildren G.Reachable :=
  fun r hr hp _ _ => reach_keeps_rule r hr hp

theorem reachable_lang : (G.restrict G.Reachable).lang = G.lang :=
  restrict_lang reach_keep_children (fun X hx _ _ => ⟨.start X hx⟩)

theorem reach_restriction_trace {a : Sigma N} (p : G.Trace a) :
    (G.restrict G.Reachable).Reachable ⟨a.1, ⟨a.2, ⟨p⟩⟩⟩ := by
  induction p with
  | start X hi =>
    exact ⟨Trace.start (G := G.restrict G.Reachable) ⟨X, ⟨Trace.start (G := G) X hi⟩⟩ hi⟩
  | child r hr j p ih =>
    obtain ⟨q⟩ := ih
    let k := keepRule G.Reachable r ⟨p⟩ (reach_keeps_rule r hr ⟨p⟩)
    have hk : k ∈ (G.restrict G.Reachable).rules :=
      ⟨r, hr, ⟨p⟩, reach_keeps_rule r hr ⟨p⟩, rfl⟩
    exact ⟨.child k hk j q⟩

theorem reachable_restriction (a : Sigma (Keep G.Reachable)) :
    (G.restrict G.Reachable).Reachable a := by
  obtain ⟨i, X, hp⟩ := a
  obtain ⟨p⟩ := hp
  exact reach_restriction_trace p

def refinementCoherent (G : Grammar h N obs) (F : Set (B obs)) : (G.refine F).Coherent where
  label := fun a => a.2.2
  ruleType := by
    rintro q ⟨r, hr, p, rfl⟩
    rfl

end P11.Grammar

namespace P11.Grammar
open scoped BigOperators
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S} {N : S → Type n}
variable (G : Grammar h N obs)

abbrev rawRefined := G.refine Set.univ
abbrev productives := G.rawRefined.restrict G.rawRefined.Productive
abbrev ReadyN := Keep G.productives.Reachable
abbrev learningRefinement : Grammar h G.ReadyN obs :=
  G.productives.restrict G.productives.Reachable

theorem learningRefinement_lang : G.learningRefinement.lang = G.lang := by
  rw [show G.learningRefinement.lang = G.productives.lang from reachable_lang,
    show G.productives.lang = G.rawRefined.lang from productives_lang,
    refine_lang]
  simp

theorem ready_rule_origin {q : Rule h G.ReadyN} (hq : q ∈ G.learningRefinement.rules) :
    ∃ r ∈ G.rules, q.op = r.op := by
  obtain ⟨r₁, hr₁, e₁⟩ := restrict_rule_origin hq
  obtain ⟨r₂, hr₂, e₂⟩ := restrict_rule_origin hr₁
  obtain ⟨r, hr, _, rfl⟩ := hr₂
  exact ⟨r, hr, e₁.trans e₂⟩

theorem ready_rules_finite [∀ i, Fintype (N i)] [∀ i, Fintype (B i)] (hg : G.rules.Finite) :
    G.learningRefinement.rules.Finite := by
  have hp : G.rawRefined.rules.Finite :=
    (G.finite_refine hg (Set.toFinite G.initial) Set.univ).1
  exact restrict_rules_finite (restrict_rules_finite hp)

def readyCoherent : G.learningRefinement.Coherent :=
  ((G.refinementCoherent Set.univ).restrict G.rawRefined.Productive).restrict
    G.productives.Reachable

theorem ready_productive (a : Sigma G.ReadyN) :
    G.learningRefinement.Productive a := by
  obtain ⟨x, dx⟩ := productive_restriction (G := G.rawRefined) ⟨a.1, a.2.val⟩
  exact ⟨x, keep_derivation reach_keep_children dx a.2.property⟩

theorem ready_reachable (a : Sigma G.ReadyN) : G.learningRefinement.Reachable a :=
  reachable_restriction a

noncomputable def readyActual (a : Sigma G.ReadyN) : O a.1 :=
  Classical.choose (G.ready_productive a)

theorem readyActual_derives (a : Sigma G.ReadyN) :
    G.learningRefinement.Derives a.1 a.2 (G.readyActual a) :=
  Classical.choose_spec (G.ready_productive a)

noncomputable def readyFintype [Fintype S] [∀ i, Fintype (N i)] [∀ i, Fintype (B i)] :
    Fintype (Sigma G.ReadyN) := by
  classical
  letI : ∀ i, Fintype (G.ReadyN i) := fun i => inferInstanceAs
    (Fintype {x : {y : N i × B i // G.rawRefined.Productive ⟨i, y⟩} //
      G.productives.Reachable ⟨i, x⟩})
  infer_instance

variable {ops : Set (TypedOp O B h)}

theorem ready_uses (uses : G.Uses ops) : G.learningRefinement.Uses ops := by
  intro q hq
  obtain ⟨r, hr, e⟩ := G.ready_rule_origin hq
  exact e.symm ▸ uses r hr

/-- Establish the characteristic sample with both size bounds using the
    actual productive/reachable typed refinement of the input grammar.
    The manifest uses the exact rule count of that refinement. -/
theorem characteristic_bound_original [Fintype S] [∀ i, Fintype (N i)] [∀ i, Fintype (B i)]
    (F : CoverFamily ops obs) (Fh : F.Complete)
    (uses : G.Uses ops) (hsub : (termModel ops obs).Substitutable G.lang)
    (hg : G.rules.Finite) (A : AdditiveSize ops) {r C : Nat}
    (hr : ∀ q ∈ G.rules, q.op.arity ≤ r) (hC : ∀ q ∈ G.rules, A.cost q.op ≤ C) :
    letI := G.readyFintype
    let nh := Fintype.card (Sigma G.ReadyN)
    let rh := (G.ready_rules_finite hg).toFinset.card
    let τ := representativeThickness (G.ready_uses uses) G.readyCoherent
      G.readyActual G.readyActual_derives A
    ∃ K : Finset (O obs),
      CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id G.lang K ∧
      K.card ≤ nh + rh ∧
      (∑ x ∈ K, A.size obs x) ≤ (nh + rh) * nh * (C + r * τ) := by
  letI := G.readyFintype
  have hsub' : (termModel ops obs).Substitutable G.learningRefinement.lang :=
    G.learningRefinement_lang.symm ▸ hsub
  have hr' : ∀ q ∈ G.learningRefinement.rules, q.op.arity ≤ r := by
    intro q hq
    obtain ⟨t, ht, he⟩ := G.ready_rule_origin hq
    rw [he]
    exact hr t ht
  have hc' : ∀ q ∈ G.learningRefinement.rules, A.cost q.op ≤ C := by
    intro q hq
    obtain ⟨t, ht, he⟩ := G.ready_rule_origin hq
    rw [he]
    exact hC t ht
  obtain ⟨K, hk, hc, hs⟩ := P11.characteristic_bound F Fh (G.ready_uses uses)
    G.readyCoherent hsub' G.readyActual G.readyActual_derives G.ready_reachable
    (G.ready_rules_finite hg) A hr' hc'
  exact ⟨K, G.learningRefinement_lang ▸ hk, hc, hs⟩

end P11.Grammar
