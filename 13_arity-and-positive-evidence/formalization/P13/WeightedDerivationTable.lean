import P13.FiniteRuleChart
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Data.Finset.Lattice.Fold

/-! Materialized min-plus rows for shortest finite derivations.
The cost of a node is its literal cost plus the costs of all
its children, counting each child position separately. -/
namespace P13.WeightedDerivation

open scoped BigOperators

structure Rule (Q : Type*) where
  head : Q
  child : List Q
  literalCost : ℕ
  deriving DecidableEq

variable {n : ℕ} (rs : Finset (Rule (Fin n)))

inductive Tree : Fin n → Type
  | node (r : Rule (Fin n)) (ok : r ∈ rs)
      (child : ∀ i : Fin r.child.length, Tree (r.child.get i)) : Tree r.head

def Tree.cost : ∀ {q}, Tree rs q → ℕ
  | _, .node r _ sub => r.literalCost + ∑ i, (sub i).cost

def Tree.nodes : ∀ {q}, Tree rs q → ℕ
  | _, .node _ _ sub => 1 + ∑ i, (sub i).nodes

inductive Fits : (h : ℕ) → ∀ {q}, Tree rs q → Prop
  | node {h} {r : Rule (Fin n)} {hr : r ∈ rs}
      {sub : ∀ i : Fin r.child.length, Tree rs (r.child.get i)} :
      (∀ i, Fits h (sub i)) → Fits (h+1) (.node r hr sub)

def liftCost (a : ℕ) : WithTop ℕ := WithTop.addHom a

theorem lift_sum (a : ℕ) {k : ℕ} (f : Fin k → ℕ) :
    liftCost (a + ∑ i, f i) = liftCost a + ∑ i, liftCost (f i) := by
  unfold liftCost
  rw [map_add,map_sum]

def ruleCost (old : Vector (WithTop ℕ) n) (r : Rule (Fin n)) : WithTop ℕ :=
  liftCost r.literalCost + ∑ i : Fin r.child.length, old.get (r.child.get i)

def layer (old : Vector (WithTop ℕ) n) : Vector (WithTop ℕ) n :=
  Vector.ofFn fun q => (rs.filter (fun r => r.head=q)).inf (ruleCost old)

def solve : ℕ → Vector (WithTop ℕ) n
  | 0 => Vector.replicate n ⊤
  | k+1 => layer rs (solve k)

theorem step_spec (h : ℕ) (q : Fin n) (B : ℕ) :
    (solve rs (h+1)).get q ≤ liftCost B ↔
      ∃ r∈rs, r.head=q ∧ ruleCost (solve rs h) r ≤ liftCost B := by
  change (Vector.ofFn fun q => (rs.filter (fun r => r.head=q)).inf (ruleCost (solve rs h)))[q.val] ≤ _ ↔ _
  rw [Vector.getElem_ofFn]
  rw [Finset.inf_le_iff (show liftCost B < ⊤ from WithTop.coe_lt_top B)]
  simp only [Finset.mem_filter,and_assoc]

theorem solves_fits (h : ℕ) {q : Fin n} (t : Tree rs q) (ht : Fits rs h t) :
    (solve rs h).get q ≤ liftCost t.cost := by
  induction ht with
  | @node h r hr sub ht ih =>
    apply (step_spec rs h r.head _).mpr
    refine ⟨r,hr,rfl,?_⟩
    unfold ruleCost Tree.cost
    rw [lift_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih i)

theorem finite_child (v : Vector (WithTop ℕ) n) (r : Rule (Fin n)) {B : ℕ}
    (h : ruleCost v r≤liftCost B) (i : Fin r.child.length) :
    ∃ b : ℕ, v.get (r.child.get i)=liftCost b := by
  have hFin := h.trans_lt ((show liftCost B < ⊤ from WithTop.coe_lt_top B))
  have hSum : (∑ i : Fin r.child.length, v.get (r.child.get i)) < ⊤ := by
    exact (le_add_of_nonneg_left (zero_le (liftCost r.literalCost))).trans_lt hFin
  have hu := (WithTop.sum_lt_top.mp hSum) i (Finset.mem_univ i)
  cases he : v.get (r.child.get i) with
  | top => exact ((WithTop.lt_top_iff_ne_top.mp hu) he).elim
  | coe b => exact ⟨b,rfl⟩

theorem fits_iff (h : ℕ) (q : Fin n) (B : ℕ) :
    (solve rs h).get q ≤ liftCost B ↔
    ∃ t : Tree rs q, Fits rs h t ∧ t.cost≤B := by
  refine ⟨?_,fun ⟨t,hH,hC⟩ => (solves_fits rs h t hH).trans (WithTop.coe_le_coe.mpr hC)⟩
  induction h generalizing q B with
  | zero => simp [solve,Vector.get,show liftCost B = (↑B : WithTop ℕ) from rfl]
  | succ h ih =>
    intro hh
    obtain ⟨r,hr,rfl,hR⟩ := (step_spec rs h q B).mp hh
    choose b hb using finite_child (solve rs h) r hR
    have he (i : Fin r.child.length) : (solve rs h).get (r.child.get i) ≤ liftCost (b i) :=
      (hb i).le
    choose t ht hw using fun i => ih (r.child.get i) (b i) (he i)
    refine ⟨.node r hr t,.node ht,?_⟩
    have hN : r.literalCost + ∑ i, b i ≤ B := by
      have hc : liftCost (r.literalCost + ∑ i, b i) ≤ liftCost B := by
        rw [lift_sum]
        simpa only [ruleCost,hb] using hR
      exact WithTop.coe_le_coe.mp hc
    exact (Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hw i) _).trans hN

end P13.WeightedDerivation
