import P13.Stage5UnmarkedMinima

/-! Weighted dependency paths are unary derivations. The one
zero-cost axiom is the source vertex. The existing finite chart,
run once on this unary table, computes all distances. -/
namespace P13.MCFG.Stage5
open P13.Lower P13.MCFG.FanOne
open P13.WeightedDerivation (liftCost)

variable {A N : Type*} {n : ℕ} (C : CountedMCFG A N) (names : N≃Fin n)

def minimumAt (row : Vector (WithTop ℕ) n) (x : N) : ℕ :=
  WithTop.recTopCoe 0 id (row.get (names x))

def computedRuleWeight (row : Vector (WithTop ℕ) n) (r : RuleId C.grammar) : ℕ :=
  letters (List.ofFn r.2.template.body).flatten +
    (List.ofFn fun j : Fin r.2.rank => minimumAt names row (r.2.child j)).sum

def computedDebit (row : Vector (WithTop ℕ) n) (r : RuleId C.grammar) : ℕ :=
  computedRuleWeight C names row r - minimumAt names row r.1

theorem computed_minimum_eq (P : ShortPlan C.grammar) (X : N) :
    minimumAt names (unmarkedMinima C names) X=P.τ X := by
  unfold minimumAt
  rw [unmarked_minima_exact C names P]
  rfl

theorem computed_debit_eq (P : ShortPlan C.grammar) (r : RuleId C.grammar) :
    computedDebit C names (unmarkedMinima C names) r=P.debit r.2 := by
  simp only [computedDebit,computedRuleWeight,computed_minimum_eq C names P,
    ShortPlan.debit,ShortPlan.ruleWeight]

def dependencySeed (start : N) : WeightedDerivation.Rule (Fin n) := ⟨names start,[],0⟩

def dependencyArc (row : Vector (WithTop ℕ) n) (r : RuleId C.grammar) (j : Fin r.2.rank) :
    WeightedDerivation.Rule (Fin n) :=
  ⟨names (r.2.child j),[names r.1],computedDebit C names row r⟩

def dependencyTable (row : Vector (WithTop ℕ) n) : Finset (WeightedDerivation.Rule (Fin n)) :=
  insert (dependencySeed names C.start) (C.ruleTable.biUnion fun r =>
    Finset.univ.image (dependencyArc C names row r))

theorem dependencyTable_exact (row : Vector (WithTop ℕ) n) (d : WeightedDerivation.Rule (Fin n)) :
    d∈dependencyTable C names row ↔
      d=dependencySeed names C.start ∨
      ∃ r∈C.ruleTable, ∃ j : Fin r.2.rank, dependencyArc C names row r j=d := by
  simp [dependencyTable]

abbrev DistanceTree (row : Vector (WithTop ℕ) n) (z : Fin n) :=
  WeightedDerivation.Tree (dependencyTable C names row) z

namespace DependencyPath

def snoc {G : Grammar A N} : {X Y : N}→(p : DependencyPath G X Y) →
    (r : Shape A N G.fan Y)→(r∈G.rules Y)→(j : Fin r.rank)→DependencyPath G X (r.child j)
  | _,_,.nil _,r,hr,j => .cons r hr j (.nil _)
  | _,_,.cons q hq i p,r,hr,j => .cons q hq i (p.snoc r hr j)

theorem snoc_cost {G : Grammar A N} (P : ShortPlan G) {X Y : N}
    (p : DependencyPath G X Y) (r : Shape A N G.fan Y)
    (hr : r∈G.rules Y) (j : Fin r.rank) :
    (p.snoc r hr j).cost P=p.cost P+P.debit r := by
  induction p with
  | nil => simp [snoc,cost]
  | cons _ _ _ _ ih => simp only [snoc,cost,ih,Nat.add_assoc]

end DependencyPath

def extendCostTree (row : Vector (WithTop ℕ) n) (r : RuleId C.grammar)
    (hr : r∈C.ruleTable) (j : Fin r.2.rank) (t : DistanceTree C names row (names r.1)) :
    DistanceTree C names row (names (r.2.child j)) :=
  .node (dependencyArc C names row r j)
    ((dependencyTable_exact C names row _).mpr (.inr ⟨r,hr,j,rfl⟩))
    (fun i => by
      change Fin 1 at i
      have hi : i=0 := Subsingleton.elim _ _
      subst i
      exact t)

theorem extend_cost (row : Vector (WithTop ℕ) n) (r : RuleId C.grammar)
    (hr : r∈C.ruleTable) (j : Fin r.2.rank) (t : DistanceTree C names row (names r.1)) :
    (extendCostTree C names row r hr j t).cost _=t.cost _+computedDebit C names row r := by
  simp [extendCostTree,WeightedDerivation.Tree.cost,dependencyArc,Fin.sum_univ_succ,Nat.add_comm]

theorem lift_path_with_prefix (P : ShortPlan C.grammar) {X Y : N}
    (p : DependencyPath C.grammar X Y)
    (base : DistanceTree C names (unmarkedMinima C names) (names X)) :
    ∃ t : DistanceTree C names (unmarkedMinima C names) (names Y),t.cost _=base.cost _+p.cost P := by
  induction p with
  | nil => exact ⟨base,by simp [DependencyPath.cost]⟩
  | @cons X Y r hr j p ih =>
    let q : RuleId C.grammar := ⟨X,r⟩
    let t := extendCostTree C names (unmarkedMinima C names) q ((C.exactRules q).mpr hr) j base
    obtain ⟨u,hU⟩ := ih t
    refine ⟨u,?_⟩
    rw [hU,show t.cost _=base.cost _+P.debit r from
      (extend_cost C names _ q ((C.exactRules q).mpr hr) j base).trans
        (congrArg (base.cost _+·) (computed_debit_eq C names P q))]
    simp [DependencyPath.cost,Nat.add_assoc]

theorem lift_dependency_path (P : ShortPlan C.grammar) {Y : N} (p : DependencyPath C.grammar C.start Y) :
    ∃ t : DistanceTree C names (unmarkedMinima C names) (names Y),t.cost _=p.cost P := by
  let row := unmarkedMinima C names
  let seed : DistanceTree C names row (names C.start) :=
    .node (dependencySeed names C.start) ((dependencyTable_exact C names row _).mpr (.inl rfl))
      (fun i => Fin.elim0 i)
  obtain ⟨t,hT⟩ := lift_path_with_prefix C names P p seed
  exact ⟨t,by simpa [seed,WeightedDerivation.Tree.cost,dependencySeed] using hT⟩

theorem restore_dependency_path (P : ShortPlan C.grammar) {Y : Fin n}
    (t : DistanceTree C names (unmarkedMinima C names) Y) :
    ∃ p : DependencyPath C.grammar C.start (names.symm Y),p.cost P=t.cost _ := by
  induction t with
  | node r hr kids ih =>
    rcases (dependencyTable_exact C names _ _).mp hr with eq|⟨q,hq,j,eq⟩
    · subst r
      change ∃ p : DependencyPath C.grammar C.start (names.symm (names C.start)),p.cost P=_
      rw [names.symm_apply_apply]
      exact ⟨.nil _,by simp [DependencyPath.cost,WeightedDerivation.Tree.cost,dependencySeed]⟩
    · subst r
      change ∃ p : DependencyPath C.grammar C.start (names.symm (names (q.2.child j))),p.cost P=_
      rw [names.symm_apply_apply]
      let z : Fin (dependencyArc C names (unmarkedMinima C names) q j).child.length :=
        ⟨0,Nat.zero_lt_one⟩
      have h := ih z
      have he : names.symm ((dependencyArc C names (unmarkedMinima C names) q j).child.get z)=q.1 := by
        change names.symm (names q.1)=q.1
        exact names.symm_apply_apply _
      rw [he] at h
      obtain ⟨p,hP⟩ := h
      refine ⟨p.snoc q.2 ((C.exactRules q).mp hq) j,?_⟩
      rw [DependencyPath.snoc_cost,hP,WeightedDerivation.Tree.cost]
      simp only [dependencyArc,List.length_singleton,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
      rw [computed_debit_eq C names P]
      exact Nat.add_comm _ _

def dependencyDistances : Vector (WithTop ℕ) n :=
  WeightedDerivation.solve (dependencyTable C names (unmarkedMinima C names)) n

theorem dependency_distances_iff (P : ShortPlan C.grammar) (Y : N) (B : ℕ) :
    (dependencyDistances C names).get (names Y)≤liftCost B ↔
      ∃ p : DependencyPath C.grammar C.start Y,p.cost P≤B := by
  unfold dependencyDistances
  rw [WeightedDerivation.solve_complete]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨p,hp⟩ := restore_dependency_path C names P t
    let lift {U V : N} (e : U=V) (q : DependencyPath C.grammar C.start U) :
        DependencyPath C.grammar C.start V := e ▸ q
    have good {U V : N} (e : U=V) (q : DependencyPath C.grammar C.start U) :
        (lift e q).cost P=q.cost P := by subst V; rfl
    exact ⟨lift (names.symm_apply_apply Y) p,(good _ _).trans_le (hp.trans_le ht)⟩
  · rintro ⟨p,hp⟩
    obtain ⟨t,ht⟩ := lift_dependency_path C names P p
    exact ⟨t,ht.trans_le hp⟩

end P13.MCFG.Stage5
