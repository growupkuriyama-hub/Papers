import P11.RankedDecomposition

namespace P11
namespace CoverFamily.LocalLists

universe u v w
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {ops : Set (TypedOp O B h)} {obs : S}
variable (P : LocalLists ops obs)
variable (leObs : O obs → O obs → Prop) [DecidableRel leObs]
variable [IsTrans (O obs) leObs] [IsAntisymm (O obs) leObs] [IsTotal (O obs) leObs]

theorem valueList_length (D : Finset (O obs)) (i : S) :
    (P.valueList leObs D i).length =
      ((D.sort leObs).map fun x => (P.values x i).length).sum := by
  simp [valueList,List.length_flatMap,List.map_attach_eq_pmap,List.map_map,Function.comp_def]

theorem contextList_length (D : Finset (O obs)) (i : S) :
    (P.contextList leObs D i).length =
      ((D.sort leObs).map fun x => (P.contexts x i).length).sum := by
  simp [contextList,List.length_flatMap,List.map_attach_eq_pmap,List.map_map,Function.comp_def]

theorem operationList_length (D : Finset (O obs)) :
    (P.operationList leObs D).length =
      ((D.sort leObs).map fun x => (P.operations x).length).sum := by
  simp [operationList,List.length_flatMap,List.map_attach_eq_pmap,List.map_map,Function.comp_def]

end CoverFamily.LocalLists
end P11

namespace P11.GroundTrees.MarkerDecoder

private theorem flatMap_count {A C : Type*} (xs : List A) (f : A → List C)
    (m : Nat) (h : ∀ x ∈ xs, (f x).length ≤ m) :
    (xs.flatMap f).length ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem sum_map_bound {A : Type*} (xs : List A) (f : A → Nat)
    (m : Nat) (h : ∀ x ∈ xs, f x ≤ m) :
    (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

abbrev fragBudget (k n : Nat) : Nat := n * (n*k+1)^k
abbrev templateBudget (k b n : Nat) : Nat :=
  (k+2)^b * (Nat.factorial (b*(k+1)) * n^(b*(k+1)))
abbrev unaryBudget (k n : Nat) : Nat :=
  Nat.factorial (k+1) * n^(k+1)
abbrev extractBudget (k b n : Nat) : Nat :=
  (k+1) * (fragBudget k n * templateBudget k b n)

theorem fragBudget_mono (k : Nat) : Monotone (fragBudget k) := by
  intro n m h
  exact Nat.mul_le_mul h
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right k h) 1) _)

theorem templateBudget_mono (k b : Nat) : Monotone (templateBudget k b) := by
  intro n m h
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem unaryBudget_mono (k : Nat) : Monotone (unaryBudget k) := by
  intro n m h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem extractBudget_mono (k b : Nat) : Monotone (extractBudget k b) := by
  intro n m h
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (fragBudget_mono k h) (templateBudget_mono k b h))

universe u
variable {k b : Nat} {B : Fin (k+1) → Type u}
variable {h : (i : Fin (k+1)) → RankValue i.val → B i}
variable {ops : Set (RankedOp h)} {obs : Fin (k+1)} {ranks : Nat → Option Nat}

namespace SemanticDecoder
variable (A : SemanticDecoder ops obs)

theorem local_budgets (d : RankValue obs.val) (i : Fin (k+1)) :
    ((A.extract ranks b).values d i).length ≤ fragBudget k (nodeCount d.val) ∧
    ((A.extract ranks b).contexts d i).length ≤ unaryBudget k (nodeCount d.val) ∧
    ((A.extract ranks b).operations d).length ≤ extractBudget k b (nodeCount d.val) := by
  refine ⟨(List.length_filterMap_le _ _).trans (rankedAddressChoices_count _ _ _), ?_, ?_⟩
  · apply (List.length_filterMap_le _ _).trans
    have hi : i.val ≤ k := by have := i.isLt; omega
    have hm : (MarkerSearch.markers [i.val]).length ≤ k+1 := by
      simpa using MarkerSearch.markers_count_le [i.val] 0 k (by simpa using hi)
    exact (recoveredTemplates_count _ _ _ _).trans (Nat.mul_le_mul (Nat.factorial_le hm)
      (Nat.pow_le_pow_right (nodeCount_pos' d.val) hm))
  · unfold extract extractBudget
    simpa only [List.length_finRange] using
      flatMap_count (List.finRange (k+1)) _ _ (fun i _ =>
        (List.length_filterMap_le _ _).trans (searchCuts_count ranks i.val k b d.val))

theorem sample_min_size (D : Finset (RankValue obs.val)) :
    D.card ≤ ((D.sort sampleLE).map fun d => nodeCount d.val).sum := by
  have aux (xs : List (RankValue obs.val)) : xs.length ≤ (xs.map fun d => nodeCount d.val).sum := by
    induction xs with
    | nil => simp
    | cons d ds ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have := nodeCount_pos' d.val
      omega
  simpa using aux (D.sort sampleLE)

/-- All three executable candidate families have polynomial size in the
    total expanded sample size, including the empty sample. -/
theorem sample_budgets (D : Finset (RankValue obs.val)) (i : Fin (k+1)) :
    let N := ((D.sort sampleLE).map fun d => nodeCount d.val).sum
    ((A.extract ranks b).valueList sampleLE D i).length ≤ N * fragBudget k N ∧
    ((A.extract ranks b).contextList sampleLE D i).length ≤ N * unaryBudget k N ∧
    ((A.extract ranks b).operationList sampleLE D).length ≤ N * extractBudget k b N := by
  intro N
  have hc : D.card ≤ N := sample_min_size D
  have hd (d : RankValue obs.val) (hm : d ∈ D.sort sampleLE) : nodeCount d.val ≤ N :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) (nodeCount d.val) (List.mem_map_of_mem (f := fun x => nodeCount x.val) hm)
  rw [CoverFamily.LocalLists.valueList_length,CoverFamily.LocalLists.contextList_length,
    CoverFamily.LocalLists.operationList_length]
  have hl := Finset.length_sort (r := sampleLE) (s := D)
  refine ⟨?_,?_,?_⟩
  · apply (sum_map_bound _ _ _ (fun d hm => ((A.local_budgets (ranks := ranks) (b := b) d i).1).trans
      (fragBudget_mono k (hd d hm)))).trans
    rw [hl]
    exact Nat.mul_le_mul_right _ hc
  · apply (sum_map_bound _ _ _ (fun d hm => ((A.local_budgets (ranks := ranks) (b := b) d i).2.1).trans
      (unaryBudget_mono k (hd d hm)))).trans
    rw [hl]
    exact Nat.mul_le_mul_right _ hc
  · apply (sum_map_bound _ _ _ (fun d hm => ((A.local_budgets (ranks := ranks) (b := b) d i).2.2).trans
      (extractBudget_mono k b (hd d hm)))).trans
    rw [hl]
    exact Nat.mul_le_mul_right _ hc

end SemanticDecoder
end P11.GroundTrees.MarkerDecoder
