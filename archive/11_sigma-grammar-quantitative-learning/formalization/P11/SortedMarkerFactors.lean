import P11.MarkerFactors

namespace P11.GroundTrees.MarkerDecoder

/-- Parameter rank is the sort. The subtype contains exactly one occurrence
    of each formal parameter. Alphabet checks are carried by the validated
    operation certificate. -/
abbrev RankValue (j : Nat) := {t : Tree // hasRank j t = true}

mutual
  theorem expand_params (ranks : Nat → Option Nat) :
      ∀ t : Template, holeLabels (expand t) = some (inspect ranks t).params
    | .param j => by
      have h : (2*j+1)/2 = j := by omega
      simp [expand,parameter,holeLabels,inspect,h]
    | .term f ts => by simp [expand,holeLabels,inspect,checkNode,expandForest_params ranks ts]
    | .call i b => expandBody_params ranks b
  theorem expandForest_params (ranks : Nat → Option Nat) :
      ∀ ts : List Template, forestLabels (expandForest ts) = some (inspectForest ranks ts).params
    | [] => rfl
    | t :: ts => by simp [expandForest,forestLabels,inspectForest,joinInfo,
        expand_params ranks t,expandForest_params ranks ts]
  theorem expandBody_params (ranks : Nat → Option Nat) :
      ∀ b : Body, holeLabels (expandBody b) = some (inspectBody ranks b).params
    | .slot _ t => expand_params ranks t
    | .term f ts => by simp [expandBody,holeLabels,inspectBody,checkNode,
        expandBodyForest_params ranks ts]
  theorem expandBodyForest_params (ranks : Nat → Option Nat) :
      ∀ ts : List Body, forestLabels (expandBodyForest ts) = some (inspectBodyForest ranks ts).params
    | [] => rfl
    | b :: bs => by simp [expandBodyForest,forestLabels,inspectBodyForest,joinInfo,
        expandBody_params ranks b,expandBodyForest_params ranks bs]
end

theorem result_rank {ranks : Nat → Option Nat} {ks : List Nat} {j : Nat} {t : Template}
    (hv : valid ranks ks j t = true) : hasRank j (expand t) = true :=
  (hasRank_spec _ _).mpr ⟨_,expand_params ranks t,((valid_profile_spec _ _ _ _).mp hv).2.2⟩

theorem profile_indices (ks : List Nat) (off : Nat) :
    (expectedProfile ks off).map Prod.fst = List.range' off ks.length := by
  induction ks generalizing off with
  | nil => rfl
  | cons k ks ih => simp [expectedProfile,List.range'_succ,ih]

theorem operand_index_nodup {ranks : Nat → Option Nat} {ks : List Nat} {j : Nat} {t : Template}
    (hv : valid ranks ks j t = true) : ((operands t).map Operand.index).Nodup := by
  have hp := ((valid_profile_spec _ _ _ _).mp hv).2.1.map Prod.fst
  rw [← operand_profile ranks t,profile_indices] at hp
  simpa [List.map_map,Function.comp_def,Operand.key] using hp.nodup_iff.mpr List.nodup_range'

theorem profile_at (ks : List Nat) (off : Nat) (q : Fin ks.length) :
    (off+q.val,ks[q.val]) ∈ expectedProfile ks off := by
  induction ks generalizing off with
  | nil => exact Fin.elim0 q
  | cons x xs ih =>
    obtain ⟨q,hq⟩ := q
    cases q with
    | zero => simp [expectedProfile]
    | succ q =>
      have he := ih (off+1) ⟨q,by simpa using hq⟩
      exact List.mem_cons_of_mem _ (by
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he)

theorem lookup_operand (ranks : Nat → Option Nat) (ks : List Nat) (j : Nat) (t : Template)
    (hv : valid ranks ks j t = true) (q : Fin ks.length) :
    ∃ a ∈ operands t, a.index = q.val ∧ a.rank = ks[q.val] ∧
      lookup (operands t) Operand.index q.val = some a := by
  have hk := profile_at ks 0 q
  have hp := ((valid_profile_spec _ _ _ _).mp hv).2.1
  rw [← operand_profile ranks t] at hp
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (hp.mem_iff.mpr hk)
  obtain ⟨hi,hr⟩ : a.index = q.val ∧ a.rank = ks[q.val] := by
    simpa [Operand.key] using he
  exact ⟨a,ha,hi,hr,hi ▸ lookup_exact (operand_index_nodup hv) ha⟩

def operandEnv (t : Template) (i : Nat) : Option Tree :=
  (lookup (operands t) Operand.index i).map Operand.tree

theorem eval_operands {ranks : Nat → Option Nat} {ks : List Nat} {j : Nat} {t : Template}
    (hv : valid ranks ks j t = true) : evalDetached (operandEnv t) (detach t) = some (expand t) := by
  apply evaluate_detach ranks _ _ ((valid_profile_spec _ _ _ _).mp hv).1
  intro x hx
  simp [operandEnv,lookup_exact (operand_index_nodup hv) hx]

/-- Each occurrence of an operand is returned at the sort prescribed by
    its position in the external profile, not traversal order. -/
def rankedOperand (ranks : Nat → Option Nat) (ks : List Nat) (j : Nat) (t : Template)
    (hv : valid ranks ks j t = true) (q : Fin ks.length) : RankValue (ks[q.val]) :=
  match h : lookup (operands t) Operand.index q.val with
  | none => False.elim (by
      obtain ⟨a,_,_,_,ha⟩ := lookup_operand ranks ks j t hv q
      rw [h] at ha
      contradiction)
  | some a => ⟨a.tree,by
      obtain ⟨b,hb,_,hr,he⟩ := lookup_operand ranks ks j t hv q
      have e : a = b := Option.some.inj (h.symm.trans he)
      subst b
      rw [← hr]
      exact operand_rank t ((valid_profile_spec _ _ _ _).mp hv).1 hb⟩

theorem rankedOperand_value (ranks : Nat → Option Nat) (ks : List Nat) (j : Nat) (t : Template)
    (hv : valid ranks ks j t = true) (q : Fin ks.length) :
    operandEnv t q.val = some (rankedOperand ranks ks j t hv q).val := by
  unfold rankedOperand operandEnv
  split
  · rename_i h
    obtain ⟨a,_,_,_,ha⟩ := lookup_operand ranks ks j t hv q
    rw [h] at ha
    contradiction
  · rename_i a ha
    simp only [ha]
    rfl

theorem operand_index_bounded {ranks : Nat → Option Nat} {ks : List Nat} {j : Nat} {t : Template}
    (hv : valid ranks ks j t = true) {a : Operand} (ha : a ∈ operands t) :
    a.index < ks.length := by
  have hp := ((valid_profile_spec _ _ _ _).mp hv).2.1.map Prod.fst
  rw [← operand_profile ranks t,profile_indices] at hp
  have hmem : a.index ∈ List.range' 0 ks.length := hp.mem_iff.mp
    (by simpa [List.map_map,Function.comp_def,Operand.key] using
      (List.mem_map_of_mem ha : a.index ∈ (operands t).map Operand.index))
  simpa using hmem

/-- The evaluator can be supplied directly with the intrinsically sorted
    operand tuple. No marker representation is used after detachment. -/
theorem evaluate_sorted (ranks : Nat → Option Nat) (ks : List Nat) (j : Nat) (t : Template)
    (hv : valid ranks ks j t = true) :
    evalDetached (fun i => if hi : i < ks.length then
       some (rankedOperand ranks ks j t hv ⟨i,hi⟩).val else none) (detach t) =
      some ((⟨expand t,result_rank hv⟩ : RankValue j).val) := by
  apply evaluate_detach ranks _ _ ((valid_profile_spec _ _ _ _).mp hv).1
  intro a ha
  rw [dif_pos (operand_index_bounded hv ha)]
  rw [← rankedOperand_value ranks ks j t hv ⟨a.index,operand_index_bounded hv ha⟩]
  simp [operandEnv,lookup_exact (operand_index_nodup hv) ha]

end P11.GroundTrees.MarkerDecoder
