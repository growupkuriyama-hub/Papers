import P13.CappedRuleBuffers

/-! Realize the simultaneous decorated tuple by actual checked unary
edits, one letter at a time. -/
namespace P13.MCFG.CappedRowAlignment

open P11.FixedTyping CappedUnaryAdapter
variable {A : Type} {r d : ℕ} {ar : Fin r → ℕ}

def editList {e : ℕ} (b : Fin e → List A × List A) (is : List (Fin e)) : List (Edit A e) :=
  is.flatMap fun i => (b i).1.reverse.map (prefixAt i) ++ (b i).2.map (suffixAt i)

private theorem replay_one {e : ℕ} (b : Fin e → List A × List A) (i j : Fin e) (x : Tuple A e) :
    (replay (editList b [i]) x j).val =
      if j = i then FreeMonoid.ofList (b i).1 * (x j).val * FreeMonoid.ofList (b i).2
      else (x j).val := by
  simp only [editList,List.flatMap_cons,List.flatMap_nil,List.append_nil,replay_append]
  rw [suffix_chain,prefix_chain]
  by_cases h : j = i <;> simp [h]

theorem replay_selected {e : ℕ} (b : Fin e → List A × List A)
    (is : List (Fin e)) (hi : is.Nodup) (x : Tuple A e) (j : Fin e) :
    (replay (editList b is) x j).val =
      if j ∈ is then FreeMonoid.ofList (b j).1 * (x j).val * FreeMonoid.ofList (b j).2
      else (x j).val := by
  induction is generalizing x with
  | nil => simp [editList,replay]
  | cons i is ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hi
    rw [show editList b (i::is) = editList b [i] ++ editList b is by simp [editList,replay]]
    rw [replay_append,ih ht,replay_one]
    by_cases h : j = i
    · subst j
      simp [hne]
    · simp [h]

private theorem universe_nodup (e : ℕ) : (List.ofFn (id : Fin e → Fin e)).Nodup := by
  rw [List.nodup_ofFn]
  exact Function.injective_id

theorem replay_all {e : ℕ} (b : Fin e → List A × List A)
    (x : Tuple A e) (j : Fin e) :
    (replay (editList b (List.ofFn id)) x j).val =
      FreeMonoid.ofList (b j).1 * (x j).val * FreeMonoid.ofList (b j).2 := by
  rw [replay_selected b _ (universe_nodup e)]
  simp

def childEdits (q : Rule A d ar) (i : Fin r) : List (Edit A (ar i)) :=
  editList (fun j => lookup ⟨i,j⟩ (ruleBuffers q)) (List.ofFn id)

def headEdits (q : Rule A d ar) : List (Edit A d) :=
  editList (fun j => ([],headSuffix q j)) (List.ofFn id)

theorem child_replay (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i)) (i : Fin r) :
    replay (childEdits q i) (x i) = decorated q x i := by
  funext j
  apply Subtype.ext
  exact replay_all _ (x i) j

theorem finite_rule_replay (q : Rule A d ar) (x : (i : Fin r) → Tuple A (ar i)) :
    replay (headEdits q) ((coreTemplate q).eval (fun i => replay (childEdits q i) (x i))) =
      q.eval x := by
  have he : (fun i => replay (childEdits q i) (x i)) = decorated q x := funext (child_replay q x)
  rw [he]
  funext j
  apply Subtype.ext
  apply FreeMonoid.toList.injective
  rw [headEdits,replay_all]
  simpa [FreeMonoid.toList_mul] using core_rule_semantics q x j

end P13.MCFG.CappedRowAlignment
