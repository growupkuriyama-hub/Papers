import P13.CappedEditBudget

/-! Weighted presentation size of the actual compiled grammar, including
written variables and rank, rather than just the rule and label counts. -/
namespace P13.MCFG.CappedRowAlignment

variable {A : Type} {r d : ℕ} {ar : Fin r → ℕ}

private theorem letters_app (v w : List (Symbol A ar)) :
    letters (v ++ w) = letters v+letters w := by
  induction v with
  | nil => simp [letters]
  | cons x xs ih => cases x <;> simp [letters,ih,Nat.add_assoc]

private theorem letters_lits (w : List A) :
    letters (w.map (Sum.inl : A → Symbol A ar)) = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [letters,ih,Nat.add_comm]

private theorem head_len (w : List A) : w.head?.toList.length ≤ w.length := by
  cases w <;> simp

private theorem last_len (w : List A) : w.getLast?.toList.length ≤ w.length := by
  cases w with
  | nil => simp
  | cons a w =>
    cases he : (a::w).getLast? <;> simp

private theorem keptBound (h : Word A) (vs : List (Var ar × Word A)) :
    letters (keptSymbols h vs) ≤ h.length + (vs.map fun p => p.2.length).sum := by
  induction vs generalizing h with
  | nil => simpa [keptSymbols,before,trailing,letters_lits] using last_len h.toList
  | cons p vs ih =>
    obtain ⟨v,w⟩ := p
    have he : keptSymbols h ((v,w)::vs) =
        h.toList.head?.toList.map Sum.inl ++ .inr v :: keptSymbols w vs := by
      simp only [keptSymbols,before,trailing,List.flatMap_cons,List.append_assoc,
        List.singleton_append,List.cons_append,List.nil_append]
    rw [he,letters_app,letters_lits,letters]
    have ht := ih w
    have hh : h.toList.head?.toList.length ≤ h.length := head_len _
    simp only [List.map_cons,List.sum_cons]
    omega

theorem core_letters_le (w : List (Symbol A ar)) : letters (core w) ≤ letters w := by
  have hMass (w : List (Symbol A ar)) :
      let p := LiteralBlocks.encode w
      p.first.length+(p.following.map fun v => v.2.length).sum = letters w := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [LiteralBlocks.encode,FreeMonoid.length_mul,letters,ih,Nat.add_assoc]
  rw [←hMass w]
  dsimp only [core]
  split
  · rw [letters_lits]
    exact (head_len _).trans (Nat.le_add_right ..)
  · exact keptBound _ _

end P13.MCFG.CappedRowAlignment

namespace P13.MCFG.CappedPrivateLabels

open P13.Lower CappedRowAlignment CappedNativeChainTree CappedUnaryAdapter
open P13.MCFG.FanOne (RuleId ruleCost)
open P13.MCFG.TupleLearning.NativeLearner (OldRule castRule)
variable {A N : Type} (G : CountedMCFG A N)

private theorem letters_flat {s : ℕ} {ar : Fin s → ℕ} (xs : List (List (Symbol A ar))) :
    letters xs.flatten = (xs.map letters).sum := by
  have app (v w : List (Symbol A ar)) : letters (v ++ w) = letters v + letters w := by
    induction v with
    | nil => simp [letters]
    | cons x xs ih => cases x <;> simp [letters,ih,Nat.add_assoc]
  induction xs with
  | nil => simp [letters]
  | cons a as ih => simp [app,ih]

private theorem read_flat {s : ℕ} {ar : Fin s → ℕ} (xs : List (List (Symbol A ar))) :
    readVars xs.flatten = (xs.map readVars).flatten := by
  have app (v w : List (Symbol A ar)) : readVars (v ++ w) = readVars v ++ readVars w := by
    induction v with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [readVars,ih]
  induction xs with
  | nil => rfl
  | cons a as ih => simp [app,ih]

private theorem charge_cast {s d e : ℕ} {ar br : Fin s → ℕ}
    (h : d=e) (hc : ar=br) (q : Rule A d ar) :
    let p := castRule h hc q
    letters (List.ofFn p.body).flatten = letters (List.ofFn q.body).flatten ∧
      (readVars (List.ofFn p.body).flatten).length = (readVars (List.ofFn q.body).flatten).length := by
  subst e
  subst br
  exact ⟨rfl,rfl⟩

private theorem main_cost (q : OldRule G) :
    ruleCost (tagged G (.inl q)) ≤ ruleCost q.val := by
  let X := headD G q 0 (Nat.zero_le _)
  let Y := finalChild G q
  let p := q.val.2.template
  let u := coreTemplate p
  have H := charge_cast X.property.symm (funext fun i => (Y i).property.symm) u
  change 1+q.val.2.rank+letters (List.ofFn
    (castRule X.property.symm (funext fun i => (Y i).property.symm) u).body).flatten+
    (readVars (List.ofFn (castRule X.property.symm (funext fun i => (Y i).property.symm) u).body).flatten).length
    ≤ 1+q.val.2.rank+letters (List.ofFn p.body).flatten+(readVars (List.ofFn p.body).flatten).length
  rw [H.1,H.2]
  have hl : letters (List.ofFn u.body).flatten ≤ letters (List.ofFn p.body).flatten := by
    simp only [letters_flat,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    exact Finset.sum_le_sum (fun i _ => core_letters_le (p.body i))
  have hv : (readVars (List.ofFn u.body).flatten).length =
      (readVars (List.ofFn p.body).flatten).length :=
    u.linear.length_eq.trans p.linear.length_eq.symm
  omega

private theorem step_cost {d : ℕ} (X Y : DLabel (skeleton G) (d:=d)) (e : Edit A d) :
    ruleCost (⟨Y.val,stepShape (skeleton G) X Y e⟩ : RuleId (skeleton G)) = d+3 := by
  have hh := charge_cast Y.property.symm (funext fun _ : Fin 1 => X.property.symm) (rule e)
  have hl : letters (List.ofFn (rule e).body).flatten = 1 := by
    simp only [letters_flat,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    change (∑ i, letters (row e i)) = 1
    simp [literal_count]
  have hv : (readVars (List.ofFn (rule e).body).flatten).length = d := by
    rw [(rule e).linear.length_eq]
    simp [enumerate,arity]
  let U := castRule Y.property.symm (funext fun _ : Fin 1 => X.property.symm) (rule e)
  change 1+1+letters (List.ofFn U.body).flatten+(readVars (List.ofFn U.body).flatten).length = _
  rw [hh.1,hh.2,hl,hv]
  omega

theorem weighted_size [Fintype N] (f : ℕ) (hF : ∀ X, G.grammar.fan X ≤ f) :
    letI := labelFintype G
    (counted G).g ≤ (f+5)*G.g := by
  classical
  letI := labelFintype G
  let e (q : OldRule G) := (∑ i : ChildPosition G q, (childEdits q.val.2.template i).length) +
    (headEdits q.val.2.template).length
  let L := ∑ q : OldRule G, e q
  let S := ∑ p ∈ G.ruleTable, ruleCost p
  have hLS : L ≤ S := by
    have h : ∑ q : OldRule G, e q ≤ ∑ q : OldRule G, ruleCost q.val := by
      apply Finset.sum_le_sum
      intro q _
      have h := edit_budget q.val.2.template
      change e q ≤ _ at h
      unfold ruleCost
      omega
    change _ ≤ ∑ q ∈ G.ruleTable.attach, ruleCost q.val at h
    simpa only [S,L,Finset.sum_attach] using h
  let debit : Tag G → ℕ
    | .inl q => ruleCost q.val
    | .inr _ => f+3
  have hd (t : Tag G) : ruleCost (tagged G t) ≤ debit t := by
    rcases t with q | (⟨q,i,k⟩ | ⟨q,k⟩)
    · exact main_cost G q
    · exact (step_cost G _ _ _).le.trans (Nat.add_le_add_right (hF _) 3)
    · exact (step_cost G _ _ _).le.trans (Nat.add_le_add_right (hF _) 3)
  have hTag : (∑ t : Tag G, debit t) = S+(f+3)*L := by
    change (∑ t : Tag G, debit t) = _
    rw [Fintype.sum_sum_type]
    simp only [debit]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma,
      smul_eq_mul]
    dsimp only [L]
    unfold e
    rw [Finset.sum_add_distrib]
    congr 1
    · change (∑ q ∈ G.ruleTable.attach, ruleCost q.val) = _
      simp only [S,Finset.sum_attach]
    · have hc : (∑ q : OldRule G, Fintype.card ((i : ChildPosition G q) × ChildStage G q i)) =
          ∑ q : OldRule G, ∑ i : ChildPosition G q, (childEdits q.val.2.template i).length := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Fintype.card_sigma]
        simp
      have hh : (∑ q : OldRule G, Fintype.card (HeadStage G q)) =
          ∑ q : OldRule G, (headEdits q.val.2.template).length := by simp
      rw [hc,hh,Nat.mul_comm]
  have hS : (∑ p ∈ (counted G).ruleTable, ruleCost p) ≤ S+(f+3)*L := by
    rw [←hTag]
    exact (Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
      (Finset.sum_le_sum fun t _ => hd t)
  have hLabels := (rules_and_labels_budget G).1
  change max 1 (Fintype.card (Label G) + ∑ p ∈ (counted G).ruleTable, ruleCost p) ≤ (f+5)*G.g
  apply max_le
  · have h1 : 1 ≤ G.g := le_max_left ..
    exact h1.trans (by nlinarith)
  · have h0 : S ≤ G.g := (Nat.le_add_left ..).trans (le_max_right ..)
    have hL : L ≤ G.g := hLS.trans h0
    have hW := Nat.mul_le_mul_left (f+3) hL
    nlinarith

end P13.MCFG.CappedPrivateLabels
