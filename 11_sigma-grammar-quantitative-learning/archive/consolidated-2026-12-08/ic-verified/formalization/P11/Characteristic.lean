import P11.Witnesses
import P11.Reach

namespace P11
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)} {N : S → Type n}

/-- The input/output and context components required by the finite
    decomposition cover. All quantifiers refer to actual one-hole terms
    and generated operands, not arbitrary functions on objects. -/
structure CoverFamily.Complete (F : CoverFamily ops obs) : Prop where
  sub_con : ∀ (D : Set (O obs)) {i : S} (c : O i → O obs) (x : O i),
    LinearContext ops i obs c → Generated ops i x → c x ∈ D →
    x ∈ (F.ofSample D).sub i ∧ c ∈ (F.ofSample D).con i
  funs : ∀ (D : Set (O obs)) (f : TypedOp O B h) (c : O f.out → O obs)
    (xs : (j : Fin f.arity) → O (f.arg j)),
    f ∈ ops → LinearContext ops f.out obs c → (∀ j, Generated ops _ (xs j)) →
    c (f.eval xs) ∈ D → f ∈ (F.ofSample D).funs

namespace Grammar

variable {G : Grammar h N obs}

theorem derives_generated (uses : G.Uses ops) {i : S} {X : N i} {x : O i}
    (d : G.Derives i X x) : Generated ops i x := by
  induction d with
  | step r hr xs _ ih => exact .step r.op (uses r hr) xs ih

/-- A type label on each nonterminal of a refined grammar, with rule coherence. -/
structure Coherent (G : Grammar h N obs) where
  label : (a : Sigma N) → B a.1
  ruleType : ∀ r ∈ G.rules,
    label ⟨r.op.out, r.lhs⟩ = r.op.evalType (fun j => label ⟨r.op.arg j, r.rhs j⟩)

theorem Coherent.derivation_type (Q : G.Coherent) {i : S} {X : N i} {x : O i}
    (d : G.Derives i X x) : h i x = Q.label ⟨i, X⟩ := by
  induction d with
  | step r hr xs _ ih =>
    rw [r.op.preserves, Q.ruleType r hr]
    exact congrArg r.op.evalType (funext ih)

namespace Trace

def context (rep : (a : Sigma N) → O a.1) :
    {a : Sigma N} → G.Trace a → (O a.1 → O obs)
  | _, .start _ _ => id
  | _, .child r _ j p => fun x =>
      p.context rep (r.op.eval (splice j (fun l _ => rep ⟨r.op.arg l, r.rhs l⟩) x))

theorem context_term (uses : G.Uses ops) (rep : (a : Sigma N) → O a.1)
    (hg : ∀ a, Generated ops a.1 (rep a)) {a : Sigma N} (p : G.Trace a) :
    LinearContext ops a.1 obs (p.context rep) := by
  induction p with
  | start => exact .hole _
  | child r hr j p ih =>
    exact ih.comp (.step r.op (uses r hr) j _ (fun l _ => hg ⟨_, r.rhs l⟩) (.hole _))

theorem accepted (actual : (a : Sigma N) → O a.1)
    (ha : ∀ a, G.Derives a.1 a.2 (actual a)) {a : Sigma N} (p : G.Trace a)
    {x : O a.1} (dx : G.Derives a.1 a.2 x) : p.context actual x ∈ G.lang := by
  induction p with
  | start X hi => exact ⟨X, hi, dx⟩
  | child r hr j p ih =>
    apply ih
    apply Derives.step (G := G) r hr
    intro l
    by_cases hl : l = j
    · subst l
      simpa only [splice_self] using dx
    · simpa only [splice_other _ _ hl] using ha ⟨_, r.rhs l⟩

theorem equal_distributions (uses : G.Uses ops) (Q : G.Coherent)
    (hsub : (termModel ops obs).Substitutable G.lang)
    (actual : (a : Sigma N) → O a.1) (ha : ∀ a, G.Derives a.1 a.2 (actual a))
    {a : Sigma N} (p : G.Trace a) {x : O a.1} (dx : G.Derives a.1 a.2 x) :
    (termModel ops obs).dist G.lang x = (termModel ops obs).dist G.lang (actual a) := by
  have hc := p.context_term uses actual (fun b => derives_generated uses (ha b))
  exact hsub (derives_generated uses dx) (derives_generated uses (ha a))
    ((Q.derivation_type dx).trans (Q.derivation_type (ha a)).symm)
    ⟨p.context actual, ⟨hc, p.accepted actual ha dx⟩,
      ⟨hc, p.accepted actual ha (ha a)⟩⟩

/-- Acceptance remains true after replacing all off-path fillers by
    representatives with the same distributions. The hole itself may
    contain any generated value with the distribution of its label. -/
theorem accepts_rep (uses : G.Uses ops) (Q : G.Coherent)
    (hsub : (termModel ops obs).Substitutable G.lang)
    (actual rep : (a : Sigma N) → O a.1) (ha : ∀ a, G.Derives a.1 a.2 (actual a))
    (hg : ∀ a, Generated ops a.1 (rep a))
    (hd : ∀ a, (termModel ops obs).dist G.lang (rep a) =
      (termModel ops obs).dist G.lang (actual a))
    {a : Sigma N} (p : G.Trace a) {x : O a.1}
    (hx : Generated ops a.1 x)
    (he : (termModel ops obs).dist G.lang x = (termModel ops obs).dist G.lang (actual a)) :
    p.context rep x ∈ G.lang := by
  induction p with
  | start X hi =>
    have hmem : id ∈ (termModel ops obs).dist G.lang (actual ⟨obs, X⟩) :=
      ⟨.hole _, ⟨X, hi, ha ⟨obs, X⟩⟩⟩
    exact ((he.symm ▸ hmem) : id ∈ (termModel ops obs).dist G.lang x).2
  | child r hr j p ih =>
    let xs := splice j (fun l _ => rep ⟨r.op.arg l, r.rhs l⟩) x
    let ys := fun l => actual ⟨r.op.arg l, r.rhs l⟩
    have gx (l) : Generated ops _ (xs l) := by
      by_cases hl : l = j
      · subst l
        simpa [xs] using hx
      · simpa [xs, hl] using hg ⟨r.op.arg l, r.rhs l⟩
    have ex (l) : (termModel ops obs).dist G.lang (xs l) =
        (termModel ops obs).dist G.lang (ys l) := by
      by_cases hl : l = j
      · subst l
        simpa [xs, ys] using he
      · simpa [xs, ys, hl] using hd ⟨r.op.arg l, r.rhs l⟩
    have hy : G.Derives _ r.lhs (r.op.eval ys) :=
      .step r hr ys (fun l => ha ⟨_, r.rhs l⟩)
    exact ih (.step r.op (uses r hr) xs gx)
      ((distribution_congruence (uses r hr) xs ys gx
        (fun l => derives_generated uses (ha ⟨_, r.rhs l⟩)) ex).trans
        (p.equal_distributions uses Q hsub actual ha hy))

end Trace
end Grammar
end P11

namespace P11
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)} {N : S → Type n}

structure SamplePlan (ops : Set (TypedOp O B h)) (G : Grammar h N obs) where
  uses : G.Uses ops
  q : G.Coherent
  sub : (termModel ops obs).Substitutable G.lang
  actual : (a : Sigma N) → O a.1
  derives : ∀ a, G.Derives a.1 a.2 (actual a)
  rep : (a : Sigma N) → O a.1
  gen : ∀ a, Generated ops a.1 (rep a)
  repType : ∀ a, h a.1 (rep a) = q.label a
  dist : ∀ a, (termModel ops obs).dist G.lang (rep a) =
    (termModel ops obs).dist G.lang (actual a)
  path : (a : Sigma N) → G.Trace a
  shortest : ∀ a, (path a).Shortest

namespace SamplePlan
variable {G : Grammar h N obs} (P : SamplePlan ops G)

def repObs (a : Sigma N) : O obs := (P.path a).context P.rep (P.rep a)

def operands (r : Rule h N) (j : Fin r.op.arity) : O (r.op.arg j) :=
  P.rep ⟨r.op.arg j, r.rhs j⟩

def ruleObs (r : Rule h N) : O obs :=
  (P.path ⟨r.op.out, r.lhs⟩).context P.rep (r.op.eval (P.operands r))

def data : Set (O obs) := Set.range P.repObs ∪ P.ruleObs '' G.rules

theorem repObs_mem (a : Sigma N) : P.repObs a ∈ G.lang :=
  (P.path a).accepts_rep P.uses P.q P.sub P.actual P.rep P.derives P.gen
    P.dist (P.gen a) (P.dist a)

theorem costed_rule_gen {r : Rule h N} (hr : r ∈ G.rules) :
    Generated ops r.op.out (r.op.eval (P.operands r)) :=
  .step r.op (P.uses r hr) (P.operands r) (fun j => P.gen ⟨_, r.rhs j⟩)

theorem ruleObs_mem {r : Rule h N} (hr : r ∈ G.rules) : P.ruleObs r ∈ G.lang := by
  let a : Sigma N := ⟨r.op.out, r.lhs⟩
  let ys := fun j => P.actual ⟨r.op.arg j, r.rhs j⟩
  have ha : G.Derives _ r.lhs (r.op.eval ys) :=
    .step r hr ys (fun j => P.derives ⟨_, r.rhs j⟩)
  have he := (P.path a).equal_distributions P.uses P.q P.sub P.actual P.derives ha
  have hc := distribution_congruence (P.uses r hr) (P.operands r) ys
    (fun j => P.gen ⟨_, r.rhs j⟩)
    (fun j => G.derives_generated P.uses (P.derives ⟨_, r.rhs j⟩))
    (fun j => P.dist ⟨_, r.rhs j⟩)
  exact (P.path a).accepts_rep P.uses P.q P.sub P.actual P.rep P.derives P.gen
    P.dist (P.costed_rule_gen hr) (hc.trans he)

theorem data_subset : P.data ⊆ G.lang := by
  rintro x (⟨a, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact P.repObs_mem a
  · exact P.ruleObs_mem hr

theorem repObs_data (a : Sigma N) : P.repObs a ∈ P.data :=
  Or.inl ⟨a, rfl⟩

theorem ruleObs_data {r : Rule h N} (hr : r ∈ G.rules) : P.ruleObs r ∈ P.data :=
  Or.inr ⟨r, hr, rfl⟩

variable {F : CoverFamily ops obs} (Fh : F.Complete)
variable {D : Set (O obs)} (hD : P.data ⊆ D)

def witnessPack : Witnesses (F.ofSample D) D G where
  rep := fun i X => ⟨P.rep ⟨i, X⟩,
    (Fh.sub_con D _ _ ((P.path ⟨i, X⟩).context_term P.uses P.rep P.gen)
      (P.gen ⟨i, X⟩) (hD (P.repObs_data ⟨i, X⟩))).1⟩
  init := by
    intro X hx
    have he := (P.path ⟨obs, X⟩).initial_unique hx (P.shortest _)
    have hm := hD (P.repObs_data ⟨obs, X⟩)
    change (P.path ⟨obs, X⟩).context P.rep (P.rep ⟨obs, X⟩) ∈ D at hm
    rw [he] at hm
    exact hm
  witnessed := by
    intro r hr
    let a : Sigma N := ⟨r.op.out, r.lhs⟩
    let c := (P.path a).context P.rep
    have hc : LinearContext ops r.op.out obs c :=
      (P.path a).context_term P.uses P.rep P.gen
    have hw : c (r.op.eval (P.operands r)) ∈ D := hD (P.ruleObs_data hr)
    have hv : c (P.rep a) ∈ D := hD (P.repObs_data a)
    refine ⟨Fh.funs D r.op c (P.operands r) (P.uses r hr) hc
      (fun j => P.gen ⟨_, r.rhs j⟩) hw,
      (Fh.sub_con D c _ hc (P.costed_rule_gen hr) hw).1, ?_⟩
    refine ⟨?_, c, (Fh.sub_con D c _ hc (P.gen a) hv).2, hw, hv⟩
    change h r.op.out (r.op.eval (P.operands r)) = h r.op.out (P.rep a)
    rw [r.op.preserves, P.repType a, P.q.ruleType r hr]
    exact congrArg r.op.evalType (funext (fun j => P.repType ⟨_, r.rhs j⟩))

include P Fh hD in
theorem exact_for_superset (hb : D ⊆ G.lang) :
    ((F.ofSample D).reconstruct D).lang = G.lang :=
  (P.witnessPack Fh hD).exact_on_target rfl hb P.sub

end SamplePlan
end P11
