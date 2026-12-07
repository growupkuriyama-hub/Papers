import P11.GrammarAddressCover

namespace P11.Saturation

universe u
variable {A : Type u} [DecidableEq A]

/-- Count calls of next, not machine instructions. The first projection
    is exactly the existing saturation implementation. -/
def countClose (R : Finset (Clause A)) : Nat → Finset A → Finset A × Nat
  | 0,s => (s,0)
  | n+1,s =>
    let t := next R s
    if t = s then (s,1) else
      let p := countClose R n t
      (p.1,p.2+1)

theorem countClose_spec (R : Finset (Clause A)) (n : Nat) (s : Finset A) :
    (countClose R n s).1 = closeFrom R n s ∧ (countClose R n s).2 ≤ n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,by simp [countClose]⟩
  | succ n ih =>
    by_cases h : next R s = s
    · simp [countClose,closeFrom,h]
    · simpa [countClose,closeFrom,h] using ih (next R s)

end P11.Saturation

namespace P11.GroundTrees.MarkerDecoder

private theorem list_flatMap_budget {X : Type*} {Y : Type*} (xs : List X) (f : X → List Y)
    (n : Nat) (h : ∀ x ∈ xs, (f x).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

universe u v
variable {k : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}
variable {N : Fin (k+1) → Type v} {obs : Fin (k+1)}
variable {G : Grammar h N obs} {ranks : Nat → Option Nat}
variable [DecidableEq (Grammar.Cell N (fun i => RankValue i.val))]

def valueBudget (k : Nat) (t : Tree) : Nat :=
  nodeCount t * (nodeCount t * k + 1)^k

theorem valueBudget_pos (k : Nat) (t : Tree) : 0 < valueBudget k t :=
  Nat.mul_pos (nodeCount_pos' t) (Nat.pow_pos (by omega))

variable (gs : GrammarSources G ranks) (P : G.FinitePresentation) (x : RankValue obs.val)

theorem address_pool_budget (M : Nat) (hn : ∀ i, (P.nts i).length ≤ M) :
    (P.pool (gs.addressCover x)).card ≤ P.sorts.length * (M * valueBudget k x.val) := by
  unfold Grammar.FinitePresentation.pool
  apply (List.toFinset_card_le _).trans
  apply list_flatMap_budget
  intro i hi
  apply (list_flatMap_budget _ _ _ ?_).trans (Nat.mul_le_mul_right _ (hn i))
  intro X hx
  rw [List.length_map]
  exact gs.address_cover_count x i

theorem address_apps_budget (b : Nat) (hb : ∀ r ∈ P.rules, r.val.op.arity ≤ b) :
    (P.apps (gs.addressCover x)).length ≤ P.rules.length * (valueBudget k x.val)^b := by
  unfold Grammar.FinitePresentation.apps
  apply (List.length_filter_le _ _).trans
  apply list_flatMap_budget
  intro r hr
  rw [List.length_map]
  exact (Grammar.FinitePresentation.tuples_count_le _ _ (fun i => gs.address_cover_count x _)).trans
    (Nat.pow_le_pow_right (valueBudget_pos k x.val) (hb r hr))

/-- The finite chart makes no more saturation rounds than the number
    of allowed cells. Both cells and application records have explicit
    polynomial cardinality bounds at fixed k and b. -/
theorem address_chart_budgets (M b : Nat) (hn : ∀ i, (P.nts i).length ≤ M)
    (hb : ∀ r ∈ P.rules, r.val.op.arity ≤ b) :
    let C := P.compile (gs.addressCover x)
    let run := Saturation.countClose C.clauses C.pool.card (∅ : Finset (Grammar.Cell N _))
    run.1 = Saturation.chart C.clauses C.pool ∧
      run.2 ≤ P.sorts.length * (M * valueBudget k x.val) ∧
      C.apps.length ≤ P.rules.length * (valueBudget k x.val)^b := by
  intro C run
  have he := Saturation.countClose_spec C.clauses C.pool.card ∅
  exact ⟨he.1,he.2.trans (address_pool_budget gs P x M hn),address_apps_budget gs P x b hb⟩

end P11.GroundTrees.MarkerDecoder
