import P13.CappedCompilerTags

/-! Relate the number of emitted child adapter rules to the actual
occurrence-indexed buffer plan. -/
namespace P13.MCFG.CappedRowAlignment

open CappedUnaryAdapter
variable {A : Type} {r d : ℕ} {ar : Fin r → ℕ}

theorem editList_length {e : ℕ} (b : Fin e → List A × List A) (is : List (Fin e)) :
    (editList b is).length = (is.map fun i => (b i).1.length + (b i).2.length).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [editList,List.flatMap_cons,List.length_append,List.length_map,List.length_reverse,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

private theorem lookup_exact {xs : List (Buffer A ar)} (hn : (xs.map Prod.fst).Nodup)
    (p : Buffer A ar) (hp : p ∈ xs) : lookup p.1 xs = p.2 := by
  induction xs with
  | nil => simp at hp
  | cons b rest ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨v,u,w⟩ := b
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [lookup]
    · have hv : p.1 ≠ v := fun he => hb (he ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)
      simp [lookup,hv,ih ht hp]

def bufferCost (p : Buffer A ar) : ℕ := p.2.1.length+p.2.2.length

theorem child_edits_eq (q : Rule A d ar) :
    (∑ i : Fin r, (childEdits q i).length) = ((ruleBuffers q).map bufferCost).sum := by
  let cost (v : Var ar) := (lookup v (ruleBuffers q)).1.length+(lookup v (ruleBuffers q)).2.length
  have h₁ (i : Fin r) : (childEdits q i).length = ∑ j : Fin (ar i), cost ⟨i,j⟩ := by
    rw [childEdits,editList_length,List.map_ofFn,List.sum_ofFn]
    rfl
  have h₂ : ((enumerate ar).map cost).sum = ∑ i : Fin r, ∑ j : Fin (ar i), cost ⟨i,j⟩ := by
    simp only [enumerate,List.map_flatten,List.sum_flatten,List.map_map,List.map_ofFn,
      Function.comp_def,List.sum_ofFn]
  rw [Finset.sum_congr rfl (fun i _ => h₁ i),←h₂]
  rw [←((buffer_permutation q).map cost).sum_eq,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have he := lookup_exact (buffer_no_conflict q) p hp
  simp [cost,Function.comp_def,he,bufferCost]

theorem head_edits_eq (q : Rule A d ar) :
    (headEdits q).length = ∑ i : Fin d, (headSuffix q i).length := by
  rw [headEdits,editList_length,List.map_ofFn,List.sum_ofFn]
  simp


private theorem buffers_bound (h : Word A) (vs : List (Var ar × Word A)) :
    ((buffers h vs).map bufferCost).sum + (if vs.isEmpty then h.toList.drop 1 |>.length else 0) ≤
      h.length + (vs.map fun v => v.2.length).sum := by
  match vs with
  | [] => simp [buffers,FreeMonoid.length]
  | [(v,w)] => simp [buffers,bufferCost,FreeMonoid.length]; omega
  | (v,w)::b::vs =>
    have ht := buffers_bound w (b::vs)
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,Nat.add_zero] at ht
    simp only [buffers,bufferCost,List.map_cons,List.sum_cons,List.isEmpty_cons,
      Bool.false_eq_true,if_false,Nat.add_zero,List.length_nil,List.length_drop,FreeMonoid.length]
    change h.length - 1 + ((buffers w (b::vs)).map bufferCost).sum ≤
      h.length + (w.length + (((b::vs).map fun v => v.2.length)).sum)
    omega

private theorem row_mass (row : List (Symbol A ar)) :
    let p := LiteralBlocks.encode row
    p.first.length + (p.following.map fun v => v.2.length).sum = letters row := by
  induction row with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [LiteralBlocks.encode,FreeMonoid.length_mul,letters,ih,Nat.add_assoc]

private theorem total_row_budget (q : Rule A d ar) (i : Fin d) :
    ((rowBuffers q i).map bufferCost).sum + (headSuffix q i).length ≤ letters (q.body i) := by
  rw [←row_mass (q.body i)]
  unfold rowBuffers headSuffix
  have hh := buffers_bound (LiteralBlocks.encode (q.body i)).first (LiteralBlocks.encode (q.body i)).following
  by_cases h : (LiteralBlocks.encode (q.body i)).following.isEmpty
  · simpa [h] using hh
  · simpa [h] using hh

private theorem letters_append (v w : List (Symbol A ar)) :
    letters (v ++ w) = letters v + letters w := by
  induction v with
  | nil => simp [letters]
  | cons a xs ih => cases a <;> simp [letters,ih,Nat.add_assoc]

private theorem letters_flatten (xs : List (List (Symbol A ar))) :
    letters xs.flatten = (xs.map letters).sum := by
  induction xs with
  | nil => simp [letters]
  | cons x xs ih => simp [letters_append,ih]

/-- Each new unary rule is paid for by one original written letter.
Both head and child edits are charged, once each. -/
theorem edit_budget (q : Rule A d ar) :
    (∑ i : Fin r, (childEdits q i).length) + (headEdits q).length ≤
      letters (List.ofFn q.body).flatten := by
  rw [child_edits_eq,head_edits_eq,letters_flatten]
  simp only [ruleBuffers,List.map_flatten,List.sum_flatten,List.map_map,
    List.map_ofFn,Function.comp_def,List.sum_ofFn,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => total_row_budget q i)


end P13.MCFG.CappedRowAlignment

namespace P13.MCFG.CappedPrivateLabels
open P13.Lower CappedRowAlignment
open P13.MCFG.FanOne (RuleId ruleCost)
open P13.MCFG.TupleLearning.NativeLearner (OldRule)
variable {A N : Type} (G : CountedMCFG A N)

theorem rules_and_labels_budget [Fintype N] :
    letI := labelFintype G
    Fintype.card (Label G) ≤ G.g ∧ (counted G).ruleTable.card ≤ G.g := by
  classical
  letI := labelFintype G
  let e (q : OldRule G) := (∑ i : ChildPosition G q,(childEdits q.val.2.template i).length) +
    (headEdits q.val.2.template).length
  have hMass : (∑ q : OldRule G, e q) + G.ruleTable.card ≤ ∑ p ∈ G.ruleTable, ruleCost p := by
    have h : (∑ q : OldRule G, (e q + 1)) ≤ ∑ q : OldRule G, ruleCost q.val := by
      apply Finset.sum_le_sum
      intro q _
      have h := edit_budget q.val.2.template
      change e q ≤ _ at h
      unfold ruleCost
      omega
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,mul_one] at h
    change _ ≤ ∑ q ∈ G.ruleTable.attach, ruleCost q.val at h
    simpa only [Finset.sum_attach] using h
  have hCard : Fintype.card (Tag G) = G.ruleTable.card + ∑ q : OldRule G, e q := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma,Fintype.card_coe,
      Finset.sum_add_distrib]
    congr 2
    · apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.card_sigma]
      simp
    · simp
  constructor
  · rw [label_card G, ← Finset.sum_add_distrib]
    change Fintype.card N + (∑ q : OldRule G, e q) ≤ _
    have h : Fintype.card N + (∑ q : OldRule G, e q) ≤
        Fintype.card N + ∑ p ∈ G.ruleTable, ruleCost p := by omega
    exact h.trans (le_max_right ..)
  · have hc : (counted G).ruleTable.card ≤ Fintype.card (Tag G) :=
      Finset.card_image_le.trans (by rw [Finset.card_univ])
    rw [hCard] at hc
    have h : (counted G).ruleTable.card ≤ Fintype.card N + ∑ p ∈ G.ruleTable, ruleCost p := by omega
    exact h.trans (le_max_right ..)

end P13.MCFG.CappedPrivateLabels
