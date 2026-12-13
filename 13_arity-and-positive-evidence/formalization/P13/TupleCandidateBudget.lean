import P13.TupleLearningSignature

/-! The submitted data alone bound the search. Even the uncapped
operator needs no hidden rank bound: every input component is
positive and the template uses it exactly once. -/
namespace P13.MCFG.TupleLearning
open P11.FixedTyping P13.Completion P13.TupleContext

variable {A : Type*} {f : ℕ}

theorem total_positive {d : ℕ} (hd : 0<d) (x : Tuple A d) : 0<totalLength x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold totalLength
  rw [List.ofFn_succ,List.sum_cons]
  have he : 0<(x 0).val.length := Nat.pos_of_ne_zero
    (FreeMonoid.length_eq_zero.not.mpr (x 0).property)
  omega

theorem total_ge_component {d : ℕ} (x : Tuple A d) (i : Fin d) :
    (x i).val.length≤totalLength x := by
  rw [totalLength,List.sum_ofFn]
  exact Finset.single_le_sum (f:=fun i => (x i).val.length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem exterior_ge_gap {d : ℕ} (E : TupleContext A d) (i : Fin (d-1)) :
    (E.gaps i).val.length≤E.exteriorLength := by
  let j : Fin d := ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le ..)⟩
  have h := Finset.single_le_sum (f:=fun i : Fin d => (E.afterHole i).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hj : E.afterHole j=(E.gaps i).val := by
    unfold afterHole
    rw [dif_pos (show j.val<d-1 from i.isLt)]
  change (E.afterHole j).length≤∑ k, (E.afterHole k).length at h
  rw [hj,←List.sum_ofFn] at h
  unfold exteriorLength
  omega

private theorem input_bound {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) (xs : ∀ i, Objects A f (src i)) :
    r≤totalLength (p.val.eval xs) ∧ ∀ i, totalLength (xs i)≤totalLength (p.val.eval xs) := by
  rw [sum_rule_weight,List.sum_ofFn]
  have hR : ∑ _ : Fin r, (1 : ℕ) ≤ ∑ i, totalLength (xs i) :=
    Finset.sum_le_sum (fun i _ => total_positive (Nat.succ_pos _) (xs i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hR
  exact ⟨hR.trans (Nat.le_add_left ..),fun i => (Finset.single_le_sum
    (f:=fun i => totalLength (xs i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left ..)⟩

/-- The literals in a context, the name, all rule inputs, the
right-hand side, and the rank are bounded before enumerating tests.
The passed test may use a length-preserving whole-word reduction. -/
theorem candidate_budget {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) (xs : ∀ i, Objects A f (src i))
    (E : TupleContext A (dst.val+1)) (x : Objects A f dst)
    (reduce : Word A→Word A) (preserves : ∀ w, (reduce w).length=w.length)
    (K : Set (Word A)) {l : ℕ} (limit : ∀ w∈K,w.length≤l)
    (_ : reduce (E.fill x)∈K) (_ : reduce (E.fill (p.val.eval xs))∈K) :
    r≤l ∧ E.left.length≤l ∧ E.right.length≤l ∧
    (∀ i, (E.gaps i).val.length≤l) ∧
    (∀ i, (x i).val.length≤l) ∧
    (∀ i j, (xs i j).val.length≤l) ∧
    (∀ j, (p.val.eval xs j).val.length≤l) := by
  rename_i hLeft hRight
  have hA := limit _ hLeft
  have hB := limit _ hRight
  rw [preserves,length_fill] at hA hB
  have hE : E.exteriorLength≤l := by omega
  have hX : totalLength x≤l := by omega
  have hZ : totalLength (p.val.eval xs)≤l := by omega
  have hInput := input_bound p xs
  refine ⟨hInput.1.trans hZ,?_,?_,fun i => (exterior_ge_gap E i).trans hE,
    fun i => (total_ge_component x i).trans hX,
    fun i j => (total_ge_component (xs i) j).trans ((hInput.2 i).trans hZ),
    fun j => (total_ge_component (p.val.eval xs) j).trans hZ⟩
  · unfold exteriorLength at hE; omega
  · unfold exteriorLength at hE; omega

end P13.MCFG.TupleLearning
