import P11.SampleSize

open scoped BigOperators
namespace P11

universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)} {N : S → Type n}
variable {G : Grammar h N obs} [Fintype (Sigma N)]

namespace SamplePlan
variable (P : SamplePlan ops G) (hg : G.rules.Finite)

noncomputable def finData : Finset (O obs) := by
  classical
  exact Finset.univ.image P.repObs ∪ hg.toFinset.image P.ruleObs

theorem coe_finData : (P.finData hg : Set (O obs)) = P.data := by
  classical
  ext x
  simp only [finData, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, Set.Finite.coe_toFinset, data]

theorem card_finData :
    (P.finData hg).card ≤ Fintype.card (Sigma N) + hg.toFinset.card := by
  classical
  unfold finData
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le))
  exact Finset.card_image_le.trans (by rw [Finset.card_univ])

end SamplePlan

def IsRepresentative (ops : Set (TypedOp O B h)) (G : Grammar h N obs)
    (Q : G.Coherent) (actual : (a : Sigma N) → O a.1) (a : Sigma N) (x : O a.1) : Prop :=
  Generated ops a.1 x ∧ h a.1 x = Q.label a ∧
  (termModel ops obs).dist G.lang x = (termModel ops obs).dist G.lang (actual a)

omit [Fintype (Sigma N)] in
theorem reps_exist (uses : G.Uses ops) (Q : G.Coherent) (actual : (a : Sigma N) → O a.1)
    (ha : ∀ a, G.Derives a.1 a.2 (actual a)) (A : AdditiveSize ops) (a : Sigma N) :
    ∃ k, ∃ x : O a.1, IsRepresentative ops G Q actual a x ∧ A.size a.1 x = k :=
  ⟨_, actual a, ⟨G.derives_generated uses (ha a), Q.derivation_type (ha a), rfl⟩, rfl⟩

noncomputable def repMin (uses : G.Uses ops) (Q : G.Coherent) (actual : (a : Sigma N) → O a.1)
    (ha : ∀ a, G.Derives a.1 a.2 (actual a)) (A : AdditiveSize ops) (a : Sigma N) : Nat := by
  classical
  exact Nat.find (reps_exist uses Q actual ha A a)

noncomputable def representativeThickness (uses : G.Uses ops) (Q : G.Coherent)
    (actual : (a : Sigma N) → O a.1) (ha : ∀ a, G.Derives a.1 a.2 (actual a))
    (A : AdditiveSize ops) : Nat :=
  Finset.univ.sup (repMin uses Q actual ha A)

omit [Fintype (Sigma N)] in
theorem repMin_spec (uses : G.Uses ops) (Q : G.Coherent) (actual : (a : Sigma N) → O a.1)
    (ha : ∀ a, G.Derives a.1 a.2 (actual a)) (A : AdditiveSize ops) (a : Sigma N) :
    ∃ x : O a.1, IsRepresentative ops G Q actual a x ∧
      A.size a.1 x = repMin uses Q actual ha A a := by
  classical
  exact Nat.find_spec (reps_exist uses Q actual ha A a)

omit [Fintype (Sigma N)] in
theorem repMin_le_actual (uses : G.Uses ops) (Q : G.Coherent) (actual : (a : Sigma N) → O a.1)
    (ha : ∀ a, G.Derives a.1 a.2 (actual a)) (A : AdditiveSize ops) (a : Sigma N) :
    repMin uses Q actual ha A a ≤ A.size a.1 (actual a) := by
  classical
  exact Nat.find_min' (reps_exist uses Q actual ha A a)
    ⟨actual a, ⟨G.derives_generated uses (ha a), Q.derivation_type (ha a), rfl⟩, rfl⟩

omit [Fintype (Sigma N)] in
theorem nullary_derivation_bound (A : AdditiveSize ops) (uses : G.Uses ops)
    (hr : ∀ q ∈ G.rules, q.op.arity = 0) {C : Nat}
    (hC : ∀ q ∈ G.rules, A.cost q.op ≤ C)
    {i : S} {X : N i} {x : O i} (d : G.Derives i X x) :
    A.size i x ≤ C := by
  cases d with
  | step q hq xs ds =>
    have hz := hr q hq
    letI : IsEmpty (Fin q.op.arity) := ⟨fun j => by
      have hj := j.isLt
      omega⟩
    rw [A.add q.op (uses q hq)]
    simpa using hC q hq

/-- The construction and both quantitative inequalities of Theorem 3.5
    for the productive, reachable, coherently typed grammar. -/
theorem characteristic_bound (F : CoverFamily ops obs) (Fh : F.Complete)
    (uses : G.Uses ops) (Q : G.Coherent) (hsub : (termModel ops obs).Substitutable G.lang)
    (actual : (a : Sigma N) → O a.1) (ha : ∀ a, G.Derives a.1 a.2 (actual a))
    (reachable : ∀ a, Nonempty (G.Trace a)) (hg : G.rules.Finite)
    (A : AdditiveSize ops) {r C : Nat} (hr : ∀ q ∈ G.rules, q.op.arity ≤ r)
    (hC : ∀ q ∈ G.rules, A.cost q.op ≤ C) :
    ∃ K : Finset (O obs),
      CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id G.lang K ∧
      K.card ≤ Fintype.card (Sigma N) + hg.toFinset.card ∧
      (∑ x ∈ K, A.size obs x) ≤
        (Fintype.card (Sigma N) + hg.toFinset.card) * Fintype.card (Sigma N) *
          (C + r * representativeThickness uses Q actual ha A) := by
  classical
  let τ := representativeThickness uses Q actual ha A
  choose rep spec hsz using repMin_spec uses Q actual ha A
  choose path shortest using fun a => Grammar.Trace.exists_shortest (reachable a)
  let P : SamplePlan ops G :=
    ⟨uses, Q, hsub, actual, ha, rep, (fun a => (spec a).1), (fun a => (spec a).2.1),
      (fun a => (spec a).2.2), path, shortest⟩
  let K := P.finData hg
  have hK : (K : Set (O obs)) = P.data := P.coe_finData hg
  have hrep (a : Sigma N) : A.size a.1 (P.rep a) ≤ τ := by
    change A.size a.1 (rep a) ≤ τ
    rw [hsz]
    exact Finset.le_sup (f := repMin uses Q actual ha A) (Finset.mem_univ a)
  have hzero : r = 0 → τ ≤ C := by
    intro hz
    refine Finset.sup_le (fun a _ => (repMin_le_actual uses Q actual ha A a).trans ?_)
    exact nullary_derivation_bound A uses (fun q hq => Nat.eq_zero_of_le_zero (hz ▸ hr q hq))
      hC (ha a)
  refine ⟨K, ?_, P.card_finData hg, ?_⟩
  · rw [hK]
    refine ⟨hK ▸ K.finite_toSet, P.data_subset, ?_⟩
    intro D _ hD hDL
    exact P.exact_for_superset Fh hD hDL
  · have hb : ∀ x ∈ K, A.size obs x ≤ Fintype.card (Sigma N) * (C + r * τ) := by
      intro x hx
      have hx' : x ∈ P.data := hK ▸ (show x ∈ (K : Set (O obs)) from hx)
      exact P.sample_value_bound A hrep hr hC hzero hx'
    calc
      _ ≤ ∑ _x ∈ K, Fintype.card (Sigma N) * (C + r * τ) :=
        Finset.sum_le_sum hb
      _ = K.card * (Fintype.card (Sigma N) * (C + r * τ)) := by simp
      _ ≤ _ := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (P.card_finData hg)

end P11

namespace P11
universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)} {N : S → Type n}
variable {G : Grammar h N obs} [Fintype (Sigma N)]

/-- Any uniform cap on the least localized derivation sizes at the
    typed pairs is also a cap on their distributional representatives. -/
theorem representativeThickness_le_derivationCap
    (uses : G.Uses ops) (Q : G.Coherent) (hsub : (termModel ops obs).Substitutable G.lang)
    (actual : (a : Sigma N) → O a.1) (ha : ∀ a, G.Derives a.1 a.2 (actual a))
    (reachable : ∀ a, Nonempty (G.Trace a)) (A : AdditiveSize ops) {τ : Nat}
    (cap : ∀ a : Sigma N, ∃ x, G.Derives a.1 a.2 x ∧ A.size a.1 x ≤ τ) :
    representativeThickness uses Q actual ha A ≤ τ := by
  classical
  apply Finset.sup_le
  intro a _
  obtain ⟨x, dx, hx⟩ := cap a
  obtain ⟨p⟩ := reachable a
  refine (Nat.find_min' (reps_exist uses Q actual ha A a)
    ⟨x, ⟨G.derives_generated uses dx, Q.derivation_type dx,
      p.equal_distributions uses Q hsub actual ha dx⟩, rfl⟩).trans hx

end P11
