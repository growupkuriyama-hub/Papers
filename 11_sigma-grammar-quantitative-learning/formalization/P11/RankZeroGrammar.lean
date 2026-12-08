import P11.RankZeroDAG
import P11.CompileReconstruction
import P11.Pruning

namespace P11.GroundTrees.RankZeroDAG

universe w n

variable {B : Unit → Type w} {h : (i : Unit) → Tree → B i}
variable {N : Unit → Type n} {G : Grammar h N ()} {C : Nat}

def envOf {m : Nat} (xs : Fin m → Tree) (i : Nat) : Tree :=
  if hi : i < m then xs ⟨i, hi⟩ else .node 0 []

/-- A semantic rule presentation by a rank-zero terminal template. -/
structure OpGraft (op : TypedOp (fun _ : Unit => Tree) B h) (C : Nat) where
  template : Template
  refs_lt : ∀ i ∈ template.refs, i < op.arity
  cost_le : template.cost ≤ C
  eval_eq : ∀ xs, template.eval (envOf xs) = op.eval xs

abbrev RuleGraft (r : Rule h N) (C : Nat) := OpGraft r.op C

abbrev Grafts (G : Grammar h N ()) (C : Nat) :=
  ∀ r ∈ G.rules, RuleGraft r C

theorem Program.trans {xs ys zs : List Tree} {l₁ l₂ c₁ c₂ : Nat}
    (p : Program C xs ys l₁ c₁) (q : Program C ys zs l₂ c₂) :
    Program C xs zs (l₁ + l₂) (c₁ + c₂) := by
  induction p with
  | nil => simpa using q
  | step t env ready bounded tail ih =>
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      Program.step t env ready bounded (ih q)

theorem Program.mem_out {xs ys : List Tree} {l c : Nat}
    (p : Program C xs ys l c) {x : Tree} (hx : x ∈ xs) : x ∈ ys := by
  induction p with
  | nil => exact hx
  | step _ _ _ _ _ ih => exact ih (List.mem_cons_of_mem _ hx)

/-- One grammar application takes one line if all whole-tree inputs
already belong to the inventory. -/
theorem RuleGraft.append {r : Rule h N} (g : RuleGraft r C)
    {xs : (j : Fin r.op.arity) → Tree} {pool : List Tree}
    (ready : ∀ j, xs j ∈ pool) :
    Program C pool (r.op.eval xs :: pool) 1 g.template.cost := by
  have hs : ∀ i ∈ g.template.refs, envOf xs i ∈ pool := by
    intro i hi
    have hv := g.refs_lt i hi
    simpa [envOf, hv] using ready ⟨i, hv⟩
  have p := Program.step g.template (envOf xs) hs g.cost_le
    (Program.nil (C := C) (g.template.eval (envOf xs) :: pool))
  simpa [g.eval_eq xs] using p

variable [Fintype (Sigma N)] [DecidableEq (Sigma N)]

/- If a missing nonterminal is productive, some missing nonterminal has
an enabled rule. Follow missing children in a finite derivation. -/
omit [Fintype (Sigma N)] in
private theorem frontier {seen : Finset (Sigma N)}
    {i : Unit} {X : N i} {t : Tree}
    (hd : G.Derives i X t) (hm : (⟨i, X⟩ : Sigma N) ∉ seen) :
    ∃ r ∈ G.rules, (⟨r.op.out, r.lhs⟩ : Sigma N) ∉ seen ∧
      ∀ j, (⟨r.op.arg j, r.rhs j⟩ : Sigma N) ∈ seen := by
  classical
  induction hd with
  | step r hr xs ds ih =>
    by_cases hall : ∀ j, (⟨r.op.arg j, r.rhs j⟩ : Sigma N) ∈ seen
    · exact ⟨r, hr, hm, hall⟩
    · push_neg at hall
      obtain ⟨j, hj⟩ := hall
      exact ih j hj

/-- The productive choices are constructed simultaneously. The fuel is
exactly the number of unseen nonterminals, not a bound on derivation height. -/
private theorem productive_program_aux (gp : Grafts G C)
    (productive : ∀ a : Sigma N, ∃ t, G.Derives a.1 a.2 t)
    (fuel : Nat) (seen : Finset (Sigma N)) (pool : List Tree)
    (fuel_eq : fuel = Fintype.card (Sigma N) - seen.card)
    (have_rep : ∀ a ∈ seen, ∃ t ∈ pool, G.Derives a.1 a.2 t) :
    ∃ out c, Program C pool out fuel c ∧
      ∀ a : Sigma N, ∃ t ∈ out, G.Derives a.1 a.2 t := by
  classical
  induction fuel generalizing seen pool with
  | zero =>
    have hs : seen = Finset.univ := Finset.eq_univ_of_card seen (by
      have := Finset.card_le_univ seen
      omega)
    exact ⟨pool, 0, .nil _, fun a => have_rep a (hs.symm ▸ Finset.mem_univ a)⟩
  | succ fuel ih =>
    have hmissing : ∃ a : Sigma N, a ∉ seen := by
      apply Classical.byContradiction
      intro hh
      have hall (a : Sigma N) : a ∈ seen := Classical.byContradiction (fun ha => hh ⟨a, ha⟩)
      have hcard : seen.card = Fintype.card (Sigma N) := by
        rw [show seen = Finset.univ from Finset.eq_univ_of_forall hall]
        exact Finset.card_univ
      omega
    obtain ⟨a, ha⟩ := hmissing
    obtain ⟨t, ht⟩ := productive a
    obtain ⟨r, hr, hnot, hsv⟩ := frontier ht ha
    let a' : Sigma N := ⟨r.op.out, r.lhs⟩
    let xs : (j : Fin r.op.arity) → Tree :=
      fun j => (have_rep ⟨r.op.arg j, r.rhs j⟩ (hsv j)).choose
    have hx (j) : xs j ∈ pool ∧ G.Derives _ (r.rhs j) (xs j) :=
      (have_rep ⟨r.op.arg j, r.rhs j⟩ (hsv j)).choose_spec
    let v := r.op.eval xs
    have step : Program C pool (v :: pool) 1 (gp r hr).template.cost :=
      (gp r hr).append (fun j => (hx j).1)
    have hp (b : Sigma N) (hb : b ∈ insert a' seen) :
        ∃ t ∈ v :: pool, G.Derives b.1 b.2 t := by
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨v, List.mem_cons_self, .step r hr xs (fun j => (hx j).2)⟩
      · obtain ⟨u, hu, hd⟩ := have_rep b hb
        exact ⟨u, List.mem_cons_of_mem _ hu, hd⟩
    obtain ⟨out, cost, tail, complete⟩ :=
      ih (insert a' seen) (v :: pool) (by
        rw [Finset.card_insert_of_not_mem hnot]
        omega) hp
    exact ⟨out, _, by simpa [Nat.add_comm] using step.trans tail, complete⟩

theorem productive_program (gp : Grafts G C)
    (productive : ∀ a : Sigma N, ∃ t, G.Derives a.1 a.2 t) :
    ∃ out c, Program C [] out (Fintype.card (Sigma N)) c ∧
      ∃ rep : Sigma N → Tree, ∀ a, rep a ∈ out ∧ G.Derives a.1 a.2 (rep a) := by
  classical
  obtain ⟨out, c, p, hr⟩ := productive_program_aux gp productive
    (Fintype.card (Sigma N)) ∅ [] (by simp) (by simp)
  exact ⟨out, c, p, fun a => (hr a).choose, fun a => (hr a).choose_spec⟩


omit [Fintype (Sigma N)] [DecidableEq (Sigma N)] in
theorem trace_program (gp : Grafts G C) (rep : Sigma N → Tree) {a : Sigma N}
    (p : G.Trace a) {x : Tree} {pool : List Tree}
    (have_rep : ∀ a, rep a ∈ pool) (hx : x ∈ pool) :
    ∃ out cost, Program C pool out p.len cost ∧ p.context rep x ∈ out := by
  induction p generalizing pool x with
  | start X hi => exact ⟨pool, 0, .nil _, hx⟩
  | child r hr j p ih =>
    let xs := splice j (fun l _ => rep ⟨r.op.arg l, r.rhs l⟩) x
    let v := r.op.eval xs
    have hxs (l) : xs l ∈ pool := by
      by_cases hl : l = j
      · subst l
        simpa only [xs, splice_self] using hx
      · simpa only [xs, splice_other _ _ hl] using have_rep ⟨_, r.rhs l⟩
    have hs : Program C pool (v :: pool) 1 (gp r hr).template.cost :=
      (gp r hr).append hxs
    obtain ⟨out, c, tail, ht⟩ := ih (pool := v :: pool)
      (fun a => List.mem_cons_of_mem _ (have_rep a)) List.mem_cons_self
    exact ⟨out, _, by simpa [Grammar.Trace.len, Nat.add_comm] using hs.trans tail, ht⟩

variable {ops : Set (TypedOp (fun _ : Unit => Tree) B h)}

/-- Core evidence bound of Proposition 6.2, over the productive, reachable
typed grammar. Does not need a bound on ordinary or typed thickness. -/
theorem characteristic_dag (gp : Grafts G C) (F : CoverFamily ops ())
    (Fh : F.Complete) (uses : G.Uses ops) (Q : G.Coherent)
    (sub : (termModel ops ()).Substitutable G.lang)
    (productive : ∀ a : Sigma N, ∃ t, G.Derives a.1 a.2 t)
    (reachable : ∀ a, Nonempty (G.Trace a)) (hg : G.rules.Finite) :
    ∃ K : Finset Tree,
      CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id G.lang K ∧
      K.card ≤ Fintype.card (Sigma N) + hg.toFinset.card ∧
      ∀ t ∈ K, dagSize t ≤ 2 * C * Fintype.card (Sigma N) := by
  classical
  obtain ⟨pool, c, p, rep, hr⟩ := productive_program gp productive
  choose path shortest using fun a => Grammar.Trace.exists_shortest (reachable a)
  let P : SamplePlan ops G :=
    ⟨uses, Q, sub, rep, (fun a => (hr a).2), rep,
      (fun a => G.derives_generated uses (hr a).2),
      (fun a => Q.derivation_type (hr a).2), (fun _ => rfl), path, shortest⟩
  let K := P.finData hg
  have hK : (K : Set Tree) = P.data := P.coe_finData hg
  refine ⟨K, ?_, P.card_finData hg, ?_⟩
  · rw [hK]
    exact ⟨hK ▸ K.finite_toSet, P.data_subset,
      fun D _ hD hb => P.exact_for_superset Fh hD hb⟩
  · intro t ht
    have hd : t ∈ P.data := hK ▸ (show t ∈ (K : Set Tree) from ht)
    rcases hd with ⟨a, rfl⟩ | ⟨r, hrr, rfl⟩
    · obtain ⟨out, cost, hp, hm⟩ :=
        trace_program gp rep (path a) (fun a => (hr a).1) (hr a).1
      have hl := (path a).length_bound (shortest a)
      exact observation_bound (p.trans hp) hm (by omega)
    · let a : Sigma N := ⟨r.op.out, r.lhs⟩
      let v := r.op.eval (P.operands r)
      have pr : Program C pool (v :: pool) 1 (gp r hrr).template.cost :=
        (gp r hrr).append (fun j => (hr ⟨_, r.rhs j⟩).1)
      obtain ⟨out, cost, ht, hm⟩ := trace_program gp rep (path a)
        (fun a => List.mem_cons_of_mem _ (hr a).1) List.mem_cons_self
      have hl := (path a).length_bound (shortest a)
      exact observation_bound ((p.trans pr).trans ht) hm (by omega)


omit [Fintype (Sigma N)] [DecidableEq (Sigma N)] in
theorem characteristic_dag_original [∀ i, Fintype (N i)] [∀ i, Fintype (B i)]
    (gp : Grafts G C) (F : CoverFamily ops ()) (Fh : F.Complete)
    (uses : G.Uses ops) (hsub : (termModel ops ()).Substitutable G.lang)
    (hg : G.rules.Finite) :
    letI := G.readyFintype
    let nh := Fintype.card (Sigma G.ReadyN)
    let rh := (G.ready_rules_finite hg).toFinset.card
    ∃ K : Finset Tree,
      CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id G.lang K ∧
      K.card ≤ nh + rh ∧ ∀ t ∈ K, dagSize t ≤ 2*C*nh := by
  classical
  letI := G.readyFintype
  have gp' : Grafts G.learningRefinement C := by
    intro q hq
    let origin := G.ready_rule_origin hq
    change OpGraft q.op C
    rw [origin.choose_spec.2]
    exact gp origin.choose origin.choose_spec.1
  have hsub' : (termModel ops ()).Substitutable G.learningRefinement.lang :=
    G.learningRefinement_lang.symm ▸ hsub
  obtain ⟨K, hk, hc, hs⟩ := characteristic_dag gp' F Fh (G.ready_uses uses)
    G.readyCoherent hsub' G.ready_productive G.ready_reachable (G.ready_rules_finite hg)
  exact ⟨K, G.learningRefinement_lang ▸ hk, hc, hs⟩


omit [Fintype (Sigma N)] [DecidableEq (Sigma N)] in
theorem locking_dag_original [∀ i, Fintype (N i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)]
    (gp : Grafts G C) (F : CoverFamily ops ())
    (E : F.ExecutableCovers) (Fh : F.Complete)
    (uses : G.Uses ops) (hsub : (termModel ops ()).Substitutable G.lang)
    (hg : G.rules.Finite) (hne : G.lang.Nonempty) :
    letI := G.readyFintype
    let nh := Fintype.card (Sigma G.ReadyN)
    let rh := (G.ready_rules_finite hg).toFinset.card
    ∃ K : Finset Tree,
      CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id G.lang K ∧
      K.card ≤ nh + rh ∧ (∀ t ∈ K, dagSize t ≤ 2*C*nh) ∧
      TxtExOn E.charts.machine.hyp E.charts.machine.lang G.lang ∧
      ∃ s, SemanticLock E.charts.machine.hyp E.charts.machine.lang G.lang s ∧
        (s.map dagSize).sum ≤ 2*C*nh*(nh + rh + 1) := by
  classical
  letI := G.readyFintype
  let nh := Fintype.card (Sigma G.ReadyN)
  let rh := (G.ready_rules_finite hg).toFinset.card
  let M := 2*C*nh
  obtain ⟨K, hk, hc, hb⟩ := characteristic_dag_original gp F Fh uses hsub hg
  have gen : ∀ x ∈ G.lang, Generated ops () x := by
    rintro x ⟨Y, _, hd⟩
    exact G.derives_generated uses hd
  obtain ⟨learns, a, ha, _, s, hs, he⟩ := E.textLearner_min_cost Fh gen hsub hk hne dagSize
  refine ⟨K, hk, hc, hb, learns, s, hs, ?_⟩
  have hsum : (∑ x ∈ K, dagSize x) ≤ M * (nh + rh) := by
    calc
      _ ≤ ∑ _x ∈ K, M := Finset.sum_le_sum hb
      _ = M * K.card := by simp [Nat.mul_comm]
      _ ≤ M * (nh + rh) := Nat.mul_le_mul_left _ hc
  have ha' : dagSize a ≤ M := hb a ha
  change (s.map dagSize).sum ≤ M * (nh + rh + 1)
  rw [he, Nat.mul_succ]
  exact Nat.add_le_add hsum ha'

end P11.GroundTrees.RankZeroDAG
