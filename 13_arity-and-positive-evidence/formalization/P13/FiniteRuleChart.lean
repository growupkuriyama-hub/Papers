import P11.TextLearner

/-! Saturating a finite chart of Horn-style rule instances. Empty
bodies are constants. Unit cycles need no separate rule: a pass
either marks a new atom or the chart is finished. -/
namespace P13.FiniteRuleChart

variable {X : Type*} [DecidableEq X]

structure Rule (X : Type*) where
  head : X
  inputs : List X
  deriving DecidableEq

variable (U : Finset X) (rs : Finset (Rule X))

def step (D : Finset X) : Finset X :=
  D ∪ (rs.filter (fun r => ∀ x∈r.inputs,x∈D)).image Rule.head

def run : ℕ→Finset X
  | 0 => ∅
  | k+1 => step rs (run k)

def limited : Finset X := run rs U.card

inductive Proves (rs : Finset (Rule X)) : X→Prop
  | rule {r : Rule X} (hr : r∈rs) (sub : ∀ x∈r.inputs, Proves rs x) :
    Proves rs r.head

theorem step_contains (D : Finset X) : D⊆step rs D :=
  Finset.subset_union_left

theorem step_rule {D : Finset X} {r : Rule X} (hr : r∈rs) (hD : ∀ x∈r.inputs,x∈D) :
    r.head∈step rs D :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr,hD⟩))

theorem run_sound (k : ℕ) : ∀ x∈run rs k, Proves rs x := by
  induction k with
  | zero => intro x hx; simp [run] at hx
  | succ k ih =>
    intro x hx
    change x∈step rs (run rs k) at hx
    rw [step,Finset.mem_union] at hx
    rcases hx with h|h
    · exact ih x h
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact .rule (Finset.mem_filter.mp hr).1 (fun y hy => ih y ((Finset.mem_filter.mp hr).2 y hy))

theorem run_subset (hU : ∀ r∈rs,r.head∈U) (k : ℕ) : run rs k⊆U := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    intro x hx
    change x∈step rs (run rs k) at hx
    rw [step,Finset.mem_union] at hx
    rcases hx with h|h
    · exact ih h
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact hU r (Finset.mem_filter.mp hr).1

theorem run_mono : Monotone (run rs) := by
  apply monotone_nat_of_le_succ
  intro k
  exact step_contains rs _

private theorem stable_preserves {k : ℕ} (h : run rs (k+1)=run rs k) :
    ∀ j≥k, run rs j=run rs k := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    change step rs (run rs j)=run rs k
    rw [ih]
    exact h

theorem stable_at_card (hU : ∀ r∈rs,r.head∈U) :
    step rs (limited U rs)=limited U rs := by
  have hs : ∃ k≤U.card, run rs (k+1)=run rs k := by
    by_contra! h
    have grow (j : ℕ) (hj : j≤U.card+1) : j≤(run rs j).card := by
      induction j with
      | zero => simp [run]
      | succ j ih =>
        have hd : j≤U.card := by omega
        have hn := ih (by omega)
        have hProper : run rs j ⊂ run rs (j+1) :=
          (Finset.ssubset_iff_subset_ne).mpr ⟨step_contains rs _,(h j hd).symm⟩
        have hk := Finset.card_lt_card hProper
        omega
    have hBad := grow (U.card+1) le_rfl
    have hLim := Finset.card_le_card (run_subset U rs hU (U.card+1))
    omega
  obtain ⟨k,hK,he⟩ := hs
  exact (stable_preserves rs he (U.card+1) (by omega)).trans
    (stable_preserves rs he U.card hK).symm

theorem limited_complete (hU : ∀ r∈rs,r.head∈U) {x : X} (hp : Proves rs x) :
    x∈limited U rs := by
  induction hp with
  | rule hr sub ih =>
    rw [←stable_at_card U rs hU]
    exact step_rule rs hr ih

theorem limited_iff (hU : ∀ r∈rs,r.head∈U) {x : X} :
    x∈limited U rs ↔ Proves rs x :=
  ⟨run_sound rs U.card x,limited_complete U rs hU⟩

def decideDerivable (x : X) : Bool := decide (x∈limited U rs)

theorem decide_correct (hU : ∀ r∈rs,r.head∈U) (x : X) :
    decideDerivable U rs x=true ↔ Proves rs x :=
  decide_eq_true_iff.trans (limited_iff U rs hU)

end P13.FiniteRuleChart
