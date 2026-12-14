import P13.BooleanBlockAutomaton
import Mathlib.Algebra.BigOperators.Fin

/-! Count vectors determine a unique sorted list of block indices.
Different vectors may spell the same word; each vector determines
one literal word, which is all that the Boolean test needs. -/
namespace P13.BooleanComparison
open scoped BigOperators
open P11.FixedTyping

variable {A : Type*} {n : ℕ}

def exponents (a : Fin n→ℕ) : List (Fin n) :=
  (List.ofFn fun j => List.replicate (a j) j).flatten

theorem exponent_count (a : Fin n→ℕ) (j : Fin n) : (exponents a).count j=a j := by
  rw [exponents,List.count_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,List.count_replicate,beq_iff_eq]
  simp [Finset.sum_ite_eq',Finset.mem_univ]

theorem exponent_pairwise (a : Fin n→ℕ) :
    (exponents a).Pairwise (fun (i j : Fin n) => i.val≤j.val) := by
  unfold exponents
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact List.pairwise_replicate.mpr (.inr le_rfl)
  · rw [List.pairwise_ofFn]
    intro i j h a ha b hb
    rw [List.eq_of_mem_replicate ha,List.eq_of_mem_replicate hb]
    exact h.le

theorem sortedFrom_pairwise {b : ℕ} {idx : List (Fin n)} (h : SortedFrom b idx) :
    (∀ i ∈ idx, Nat.le b i.val) ∧ idx.Pairwise (fun i j => i.val≤j.val) := by
  induction h with
  | nil => exact ⟨by simp,List.Pairwise.nil⟩
  | @cons b i idx hb _ ih =>
    refine ⟨?_,List.pairwise_cons.mpr ⟨ih.1,ih.2⟩⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hJ
    · exact hb
    · exact hb.trans (ih.1 j hJ)

theorem sortedFrom_of_pairwise {idx : List (Fin n)} (h : idx.Pairwise (fun i j => i.val≤j.val))
    {b : ℕ} (hB : ∀ i ∈ idx, Nat.le b i.val) : SortedFrom b idx := by
  induction idx generalizing b with
  | nil => exact .nil b
  | cons a idx ih =>
    have hp := List.pairwise_cons.mp h
    exact .cons (hB a List.mem_cons_self) (ih hp.2 hp.1)

theorem exponent_sorted (a : Fin n→ℕ) : SortedFrom 0 (exponents a) :=
  sortedFrom_of_pairwise (exponent_pairwise a) (fun _ _ => Nat.zero_le _)

theorem exact_exponents {idx : List (Fin n)} {b : ℕ} (h : SortedFrom b idx)
    {a : Fin n→ℕ} (hCount : ∀ j,idx.count j=a j) : idx=exponents a := by
  refine List.Perm.eq_of_sorted (le:=fun i j : Fin n => i.val≤j.val)
    (fun i j _ _ h₁ h₂ => Fin.ext (Nat.le_antisymm h₁ h₂))
    (sortedFrom_pairwise h).2 (exponent_pairwise a) (List.perm_iff_count.mpr ?_)
  intro j
  rw [exponent_count,hCount]

def exponentWord (u : Fin n→PosWord A) (a : Fin n→ℕ) : Word A :=
  FreeMonoid.ofList (catBlocks u (exponents a))

theorem power_word (u : PosWord A) (j : ℕ) :
    FreeMonoid.ofList ((List.replicate j u.val.toList).flatten)=u.val^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons,FreeMonoid.ofList_append,
      FreeMonoid.ofList_toList,ih,pow_succ']

theorem exponent_product (u : Fin n→PosWord A) (a : Fin n→ℕ) :
    exponentWord u a = (List.ofFn fun j => (u j).val^(a j)).prod := by
  have hSingle (j : Fin n) (k : ℕ) :
      FreeMonoid.ofList ((List.replicate k j).flatMap (word u))=(u j).val^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.flatMap_cons,FreeMonoid.ofList_append,ih,pow_succ']
      simp only [word,FreeMonoid.ofList_toList]
  have hAux (l : List (Fin n)) : FreeMonoid.ofList
      (catBlocks u ((l.map (fun j => List.replicate (a j) j)).flatten)) =
        (l.map (fun j => (u j).val^(a j))).prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [catBlocks,List.map_cons,List.flatten_cons,List.flatMap_append,FreeMonoid.ofList_append,
        List.prod_cons] at ih ⊢
      rw [hSingle,ih]
  simpa only [List.map_ofFn,Function.comp_def,id_eq,exponentWord,exponents] using hAux (List.ofFn id)

end P13.BooleanComparison
