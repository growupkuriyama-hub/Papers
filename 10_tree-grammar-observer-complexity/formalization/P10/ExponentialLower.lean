import P10.RareBudget

namespace P10

def InClass {S : Signature.{0}} {A : Type} (a : Algebra S A)
    (L : Set (Term S)) : Prop :=
  Regular L ∧ HSubstitutable a L

theorem RTG.typedThickness_unique_type_lower {S : Signature.{0}} {A Q : Type}
    [Fintype A] [Fintype Q] (g : RTG S Q) (a : Algebra S A)
    (b : Term S) (hb : g.lang b)
    (hu : ∀ t, g.lang t → t.eval a = b.eval a → t=b) :
    b.nodes ≤ g.typedThickness a := by
  obtain ⟨q,hq,hb⟩ := hb
  let p := (q,b.eval a)
  have hr : g.realizes a p.1 p.2 := ⟨b,hb,rfl⟩
  have hm : p ∈ g.realizedPairs a := (g.mem_realizedPairs a p).mpr hr
  obtain ⟨t,⟨ht,he⟩,hsize,_⟩ := minimumSize_attains hr
  have htb : t=b := hu t ⟨q,hq,ht⟩ he
  unfold RTG.typedThickness
  exact htb ▸ (hsize ▸ Finset.le_sup
    (f := fun (p : Q × A) => minimumSize (fun t => g.Derives p.1 t ∧ t.eval a = p.2)) hm)

theorem Rooted2.exists_tall_rare {S : Signature.{0}} {A : Type}
    (r : Rooted2 S) (a : Algebra S A) {S₀ R : A → Prop}
    (hr : RelativeConjunction (r.eval a) S₀ R) (good : Term S)
    (hg : R (good.eval a)) (size : Nat) :
    ∃ seed : Term S, R (seed.eval a) ∧ size < seed.nodes := by
  refine ⟨r.rare good size,r.rare_type a hr hg size,?_⟩
  have hgrow : size < 2^size := by
    induction size with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  exact hgrow.trans_le (r.rare_nodes good size)

-- Theorem 5.5. The class-wide hypotheses are imposed on the learner,
-- separately for characteristic samples and syntactically locking sequences.
theorem relative_conjunctive_exponential_lower {S : Signature.{0}} [Finite S.Symbol]
    {A : Type} [Fintype A] (a : Algebra S A) (d : TwoContext S)
    (P R : A → Prop) (hrel : RelativeConjunction (d.eval a) P R)
    (hreal : ∀ p, P p → ∃ t : Term S, t.eval a = p) :
    ∃ c : Nat, ∀ n : Nat, 1 ≤ n →
      ∃ (Q : Type) (iq : Fintype Q), letI := iq
      ∃ g : RTG S Q,
        (∀ q, g.productive q) ∧ g.ruleCount ≤ c*n+c ∧
        g.ordinaryThickness ≤ c*(n+1) ∧ 2^n ≤ g.typedThickness a ∧
        InClass a g.lang ∧
        (∀ (H : Type) (hyp : Set (Term S) → H) (out : H → Language (Term S)),
          (∀ L, InClass a L → ∃ K, CharSample hyp out L K) →
          ∀ K, CharSample hyp out g.lang K → ∃ t ∈ K, 2^n ≤ t.nodes) ∧
        (∀ (H : Type) (hyp : List (Term S) → H) (out : H → Language (Term S)),
          (∀ L, InClass a L → TxtExOn hyp out L) →
          ∀ s, Locking hyp out g.lang s → ∃ t ∈ s, 2^n ≤ t.nodes) := by
  obtain ⟨r,P',R',hr,hreal'⟩ := d.relative_root a P R hrel hreal
  obtain ⟨p,hp⟩ := hr.nonempty
  obtain ⟨q,hq,hq'⟩ := hr.proper
  obtain ⟨good,hgood⟩ := hreal' p (hr.subset _ hp)
  obtain ⟨bad,hbad⟩ := hreal' q hq
  have hg : R' (good.eval a) := hgood.symm ▸ hp
  have hb : P' (bad.eval a) := hbad.symm ▸ hq
  have hbn : ¬ R' (bad.eval a) := hbad.symm ▸ hq'
  obtain ⟨seed,hs,htall⟩ := r.exists_tall_rare a hr good hg (r.variantBudget good bad)
  let V := rareTemplateBudget r seed good bad
  let K := 2*r.shellNodes + good.nodes + bad.nodes
  let c := 2*V + V*(seed.nodes+K)
  refine ⟨c,?_⟩
  intro n hn
  let m := preciseRareMacro r seed good bad n
  let g := m.compile
  let L := r.level seed good bad n
  have hlang : g.lang = L := preciseRareMacro_language r seed good bad n htall
  have hsub : HSubstitutable a L := by
    intro u v _ hv
    exact r.level_substitutable_tall_seed seed good bad n htall u v hv
  have hL : InClass a L := ⟨r.level_regular seed good bad n, hsub⟩
  have hprod := preciseRareMacro_productive_and_ordinary r seed good bad n htall
  refine ⟨m.State,inferInstance,g,hprod.1,?_,?_,?_,hlang.symm ▸ hL,?_,?_⟩
  · calc
      _ ≤ (n+1)*(2*V) := preciseRareMacro_rule_count r seed good bad n
      _ ≤ (n+1)*c := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = c*n+c := by rw [Nat.mul_comm (n+1) c, Nat.mul_add, Nat.mul_one]
  · apply hprod.2.trans
    have hM : thinBudget r seed good bad n ≤ (seed.nodes+K)*(n+1) := by
      change seed.nodes+n*K ≤ (seed.nodes+K)*(n+1)
      calc
        _ ≤ (seed.nodes+K) + n*(seed.nodes+K) :=
          Nat.add_le_add (Nat.le_add_right _ _)
            (Nat.mul_le_mul_left n (Nat.le_add_left _ _))
        _ = _ := by rw [Nat.mul_comm (seed.nodes+K) (n+1), Nat.add_mul, Nat.one_mul, Nat.add_comm]
    calc
      _ ≤ V*((seed.nodes+K)*(n+1)) := Nat.mul_le_mul_left V hM
      _ = (V*(seed.nodes+K))*(n+1) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · apply (r.rare_nodes seed n).trans
    apply g.typedThickness_unique_type_lower a (r.rare seed n)
    · exact hlang.symm ▸ r.rare_mem seed good bad n
    · intro t ht htype
      have ht' : r.level seed good bad n t := by
        change L t
        rw [← hlang]
        exact ht
      apply (r.rare_unique a hr hs (hr.subset _ hg) hb hbn n t ht').mp
      exact htype.symm ▸ r.rare_type a hr hs n
  · intro H hyp out hall U hu
    let L' := (L : Set (Term S)) \ ({r.rare seed n} : Set (Term S))
    have hL' : InClass a L' :=
      r.level_deleted_regular_substitutable a hr hs (hr.subset _ hg) hb hbn n hL.1 hsub
    obtain ⟨J,hJ⟩ := hall L' hL'
    have hu' : CharSample hyp out L U := by rw [← hlang]; exact hu
    exact r.level_sample_contains_large_tree seed good bad n hu' hJ
  · intro H hyp out hall s hl
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 :=
      ⟨n-1,by omega⟩
    let L' := (r.level seed good bad (k+1) : Set (Term S)) \ ({r.rare seed (k+1)} : Set (Term S))
    have hL' : InClass a L' :=
      r.level_deleted_regular_substitutable a hr hs (hr.subset _ hg) hb hbn _ hL.1 hsub
    have hl' : Locking hyp out L s := by rw [← hlang]; exact hl
    exact r.level_lock_contains_large_tree a hr hs (hr.subset _ hg) hb hbn k
      hl' (hall _ hL')

end P10
