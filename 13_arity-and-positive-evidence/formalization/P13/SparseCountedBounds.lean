import P13.SparseCountedGrammar
import P13.SparseAuxiliaryBounds

/-! Exact rank cap and linear counted size for the finite sparse
grammar. The estimate counts distinct rules, not a parse forest. -/
namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

theorem counted_good (hG : G.grammar.Good) : (counted G).grammar.Good := by
  intro X p hp
  rcases new_rules G p hp with ⟨q,he⟩|⟨a,he⟩
  · exact Eq.mp (congrArg (fun q : RuleId (counted G).grammar => q.2.template.Ordered ∧ q.2.template.NonAdjacent) he)
      (lifted_good G hG q)
  · exact Eq.mp (congrArg (fun q : RuleId (counted G).grammar => q.2.template.Ordered ∧ q.2.template.NonAdjacent) he)
      (auxiliary_good G a)

theorem counted_rank {f r : ℕ} (hF : ∀ X, G.grammar.fan X≤f) (hR : G.RuleRankLE r) :
    (counted G).RuleRankLE (max 2 (r+f*r+f)) := by
  intro X p hp
  rcases new_rules G p hp with ⟨q,he⟩|⟨a,he⟩
  · have h := hR q.val.1 q.val.2 ((G.exactRules _).mp q.property)
    have hMul := Nat.mul_le_mul_left f h
    have hLift := (lifted_rank G q f hF).trans (show q.val.2.rank+f*q.val.2.rank+f≤r+f*r+f by omega)
    exact Eq.mp (congrArg (fun q : RuleId (counted G).grammar => q.2.rank≤max 2 (r+f*r+f)) he)
      (hLift.trans (le_max_right ..))
  · exact Eq.mp (congrArg (fun q : RuleId (counted G).grammar => q.2.rank≤max 2 (r+f*r+f)) he)
      ((auxiliary_rank G a).trans (le_max_left ..))

theorem counted_all (h : G.UsesAllLabels) : (counted G).UsesAllLabels := by
  intro X
  cases X with
  | inl X =>
    obtain ⟨p,hp⟩ := h X
    let q : OldRule G := ⟨⟨X,p⟩,(G.exactRules _).mpr hp⟩
    exact ⟨lifted G q,lifted_legal G q⟩
  | inr a => exact ⟨auxiliary G a,auxiliary_legal G a⟩

private theorem literal_none_zero {r : ℕ} {ar : Fin r→ℕ} (ps : List (Symbol A ar))
    (h : ∀ a : A, Sum.inl a∉ps) : letters ps=0 := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    cases z with
    | inl a => exact (h a (List.mem_cons_self ..)).elim
    | inr v => exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem literal_count_cast {r d e : ℕ} {ar br : Fin r→ℕ}
    (h : d=e) (hc : ar=br) (p : Rule A d ar) :
    letters (List.ofFn (castRule h hc p).body).flatten=letters (List.ofFn p.body).flatten := by
  subst e
  subst br
  rfl

private theorem variable_count_cast {r d e : ℕ} {ar br : Fin r→ℕ}
    (h : d=e) (hc : ar=br) (p : Rule A d ar) :
    (readVars (List.ofFn (castRule h hc p).body).flatten).length=(readVars (List.ofFn p.body).flatten).length := by
  subst e
  subst br
  rfl

theorem lifted_cost (q : OldRule G) :
    ruleCost (H:=(counted G).grammar) ⟨.inl q.val.1,lifted G q⟩≤2*ruleCost q.val := by
  change 1+(lifted G q).rank+letters (List.ofFn (lifted G q).template.body).flatten+
    (readVars (List.ofFn (lifted G q).template.body).flatten).length ≤ 2*ruleCost q.val
  change 1+(_ + (lettersList q.val.2.template).length)+
    letters (List.ofFn (castRule rfl (lifted_arity G q).symm (expanded q.val.2.template)).body).flatten+
    (readVars (List.ofFn (castRule rfl (lifted_arity G q).symm (expanded q.val.2.template)).body).flatten).length≤_
  rw [literal_count_cast,variable_count_cast]
  have hZero : letters (List.ofFn (expanded q.val.2.template).body).flatten=0 := by
    apply literal_none_zero
    intro a ha
    obtain ⟨row,hRow,hA⟩ := List.mem_flatten.mp ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hRow
    exact sparseBody_no_letters _ i a hA
  have he := (expanded q.val.2.template).linear.length_eq
  rw [enumerate_augmented,List.length_append,List.length_map,List.length_ofFn,
    ←q.val.2.template.linear.length_eq] at he
  rw [hZero,he]
  have hK := lettersList_count_le q.val.2.template
  unfold ruleCost
  omega

theorem auxiliary_cost (a : Aux G) :
    ruleCost (H:=(counted G).grammar) ⟨.inr a,auxiliary G a⟩≤5 := by
  rcases a with ⟨q,j,⟨b,h⟩⟩
  cases b with
  | literal a =>
    change 1+0+letters (List.ofFn (castRule rfl _ (BlockProgram.rule (.literal a)).template).body).flatten+
      (readVars (List.ofFn (castRule rfl _ (BlockProgram.rule (.literal a)).template).body).flatten).length≤5
    rw [literal_count_cast,variable_count_cast]
    exact (show 2≤5 by decide)
  | concat l r =>
    change 1+2+letters (List.ofFn (castRule rfl (concat_arity G q j l r h).symm
      (BlockProgram.rule (.concat l r)).template).body).flatten+
      (readVars (List.ofFn (castRule rfl (concat_arity G q j l r h).symm
      (BlockProgram.rule (.concat l r)).template).body).flatten).length≤5
    rw [literal_count_cast,variable_count_cast]
    exact (show 5≤5 by decide)

variable [Fintype N]

noncomputable instance : Fintype (Label G) := inferInstanceAs (Fintype (N⊕Aux G))

theorem sparse_counted_size : (counted G).g≤14*G.g := by
  classical
  let old : OldRule G→RuleId (counted G).grammar := fun q => ⟨.inl q.val.1,lifted G q⟩
  let aux : Aux G→RuleId (counted G).grammar := fun a => ⟨.inr a,auxiliary G a⟩
  let cost := ruleCost (H:=(counted G).grammar)
  have hAux : (∑ a : Aux G, cost (aux a))≤5*Fintype.card (Aux G) := by
    calc
      _ ≤ ∑ _a : Aux G, (5:ℕ) := Finset.sum_le_sum fun a _ => auxiliary_cost G a
      _ = _ := by simp [Nat.mul_comm]
  have hOld : (∑ q : OldRule G, cost (old q))≤2*(∑ q∈G.ruleTable,ruleCost q) := by
    calc
      _ ≤ ∑ q : OldRule G, 2*ruleCost q.val := Finset.sum_le_sum fun q _ => lifted_cost G q
      _ = _ := by rw [←Finset.mul_sum,Finset.univ_eq_attach,Finset.sum_attach]
  have hTotal : (∑ q∈(counted G).ruleTable,cost q)≤
      2*(∑ q∈G.ruleTable,ruleCost q)+5*Fintype.card (Aux G) := by
    change (∑ q ∈ Finset.univ.image old ∪ Finset.univ.image aux, cost q)≤_
    have hd : Disjoint (Finset.univ.image old) (Finset.univ.image aux) := by
      rw [Finset.disjoint_left]
      intro x hl hr
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨a,_,he⟩ := Finset.mem_image.mp hr
      exact Sum.noConfusion (congrArg Sigma.fst he)
    rw [Finset.sum_union hd]
    exact Nat.add_le_add ((Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans hOld)
      ((Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans hAux)
  have hc := aux_count_le_rules G
  have hLabel : Fintype.card (Label G)=Fintype.card N+Fintype.card (Aux G) := Fintype.card_sum
  have hBase : Fintype.card N+(∑ q∈G.ruleTable,ruleCost q)≤G.g := le_max_right ..
  have hOne : 1≤G.g := le_max_left ..
  change max 1 (Fintype.card (Label G)+∑ q∈(counted G).ruleTable,cost q)≤_
  rw [max_le_iff,hLabel]
  omega

end P13.MCFG.SparseConversion
