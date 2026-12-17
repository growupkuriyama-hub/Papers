import P10.SwitchCheckerExample

namespace P10

abbrev elementarySig := semigroupSignature Bool

def elementaryGrammar (n : Nat) : RTG elementarySig (Fin (n+1)) where
  start q := q.val=n
  rule q f qs := match f with
    | some false => True
    | some true => q.val=0
    | none => 0<q.val ∧ ∀ i, (qs i).val=q.val-1

def elementaryObserver (useXor : Bool) : Algebra elementarySig Bool :=
  namedBinaryObserver (fun x y => if useXor then x ^^ y else x && y)

def elementaryLeaf (b : Bool) : Term elementarySig :=
  .node (some b) (fun i => Fin.elim0 i)

def elementaryNode (t u : Term elementarySig) : Term elementarySig :=
  .node none (![t,u] : Fin 2 → Term elementarySig)

def elementaryTrue (useXor : Bool) : Nat → Term elementarySig
  | 0 => elementaryLeaf true
  | n+1 =>
    let t := elementaryTrue useXor n
    elementaryNode t (if useXor then elementaryLeaf false else t)

def elementaryCost (useXor : Bool) (n : Nat) : Nat :=
  if useXor then 2*n+1 else 2^(n+1)-1

@[simp] theorem elementaryLeaf_nodes (b : Bool) : (elementaryLeaf b).nodes=1 := by
  rw [elementaryLeaf,Term.nodes_node]
  cases b <;> rfl

@[simp] theorem elementaryLeaf_eval (useXor b : Bool) :
    (elementaryLeaf b).eval (elementaryObserver useXor)=b := rfl

theorem elementaryNode_nodes (t u : Term elementarySig) :
    (elementaryNode t u).nodes=1+t.nodes+u.nodes := by
  simp [elementaryNode,Term.nodes_node,Fin.sum_univ_two,Nat.add_assoc]

theorem elementaryCost_step (useXor : Bool) (n : Nat) :
    elementaryCost useXor (n+1) =
      if useXor then elementaryCost useXor n+2 else 1+2*elementaryCost useXor n := by
  cases useXor
  · simp only [elementaryCost,Bool.false_eq_true,if_false,Nat.pow_succ (n := n+1)]
    have h : 1 ≤ 2^(n+1) := Nat.pow_pos (by decide)
    omega
  · simp [elementaryCost]; omega

theorem elementaryCost_mono (useXor : Bool) : Monotone (elementaryCost useXor) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [elementaryCost_step]
  cases useXor
  · simp; omega
  · simp

theorem elementaryTrue_nodes (useXor : Bool) (i : Nat) :
    (elementaryTrue useXor i).nodes=elementaryCost useXor i := by
  induction i with
  | zero => cases useXor <;> rfl
  | succ i ih =>
    rw [elementaryTrue,elementaryNode_nodes,ih,elementaryCost_step]
    cases useXor <;> simp [ih] <;> omega

theorem elementaryTrue_eval (useXor : Bool) (i : Nat) :
    (elementaryTrue useXor i).eval (elementaryObserver useXor)=true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases useXor
    · change ((elementaryTrue false i).eval (elementaryObserver false) &&
        (elementaryTrue false i).eval (elementaryObserver false))=true
      rw [ih]
      rfl
    · change ((elementaryTrue true i).eval (elementaryObserver true) ^^ false)=true
      rw [ih]
      rfl

theorem elementaryGrammar_leaf_false (n : Nat) (q : Fin (n+1)) :
    (elementaryGrammar n).Derives q (elementaryLeaf false) :=
  .node (qs := fun i => Fin.elim0 i) trivial (fun i => Fin.elim0 i)

theorem elementaryGrammar_true_witness (useXor : Bool) (n i : Nat) (hi : i<n+1) :
    (elementaryGrammar n).Derives ⟨i,hi⟩ (elementaryTrue useXor i) := by
  induction i with
  | zero => exact .node (qs := fun i => Fin.elim0 i) rfl (fun i => Fin.elim0 i)
  | succ i ih =>
    let q : Fin (n+1) := ⟨i,by omega⟩
    have hq : 0 < i + 1 ∧ ∀ _ : Fin 2, q.val=(i+1)-1 := ⟨by omega,fun _ => rfl⟩
    have hl : (elementaryGrammar n).Derives q (elementaryTrue useXor i) := ih q.isLt
    have hr : (elementaryGrammar n).Derives q
        (if useXor then elementaryLeaf false else elementaryTrue useXor i) := by
      cases useXor
      · exact hl
      · exact elementaryGrammar_leaf_false _ _
    apply RTG.Derives.node (qs := fun _ => q) hq
    intro j
    have hall : ∀ j : Fin 2, j=0 ∨ j=1 := by decide
    rcases hall j with rfl | rfl
    · exact hl
    · exact hr

theorem elementaryGrammar_true_lower (useXor : Bool) {n : Nat} {q : Fin (n+1)}
    {t : Term elementarySig} (h : (elementaryGrammar n).Derives q t)
    (he : t.eval (elementaryObserver useXor)=true) : elementaryCost useXor q.val≤t.nodes := by
  induction h with
  | @node q f qs cs hr hcs ih =>
    cases f with
    | some b =>
      cases b
      · contradiction
      · have h0 : q.val=0 := hr
        rw [h0]
        simpa [elementaryCost] using (Term.nodes_pos (@Term.node elementarySig (some true) cs))
    | none =>
      obtain ⟨hpos,hq⟩ : 0<q.val ∧ ∀ i : Fin 2, (qs i).val=q.val-1 := hr
      let i := q.val-1
      have hi : q.val=i+1 := by dsimp [i]; omega
      have hb (j : Fin 2) (htrue : (cs j).eval (elementaryObserver useXor)=true) :
          elementaryCost useXor i≤(cs j).nodes := by simpa only [hq j] using ih j htrue
      rw [hi,elementaryCost_step,Term.nodes_node]
      rw [Fin.sum_univ_two]
      cases useXor
      · change ((cs 0).eval (elementaryObserver false) &&
          (cs 1).eval (elementaryObserver false))=true at he
        rw [Bool.and_eq_true] at he
        have h0 := hb 0 he.1
        have h1 := hb 1 he.2
        simp only [Bool.false_eq_true,if_false] at *
        omega
      · change ((cs 0).eval (elementaryObserver true) ^^
          (cs 1).eval (elementaryObserver true))=true at he
        have hB : (cs 0).eval (elementaryObserver true)=true ∨
            (cs 1).eval (elementaryObserver true)=true := by
          cases h0 : (cs 0).eval (elementaryObserver true) <;>
            cases h1 : (cs 1).eval (elementaryObserver true) <;> simp_all
        simp only [if_true]
        rcases hB with h0 | h1
        · have hb0 := hb 0 h0
          have := (cs 1).nodes_pos
          omega
        · have hb1 := hb 1 h1
          have := (cs 0).nodes_pos
          omega

theorem elementaryGrammar_theta (n : Nat) : (elementaryGrammar n).ordinaryThickness=1 := by
  have h (q : Fin (n+1)) : (elementaryGrammar n).productive q :=
    ⟨_,elementaryGrammar_leaf_false n q⟩
  apply le_antisymm
  · unfold RTG.ordinaryThickness
    apply Finset.sup_le
    intro q _
    obtain ⟨_,_,he,hmin⟩ := minimumSize_attains (h q)
    rw [←he]
    exact (hmin _ (elementaryGrammar_leaf_false n q)).trans (by simp)
  · obtain ⟨u,_,hu⟩ := (elementaryGrammar n).ordinaryThickness_attains 0 (h 0)
    exact (Nat.succ_le_of_lt u.nodes_pos).trans hu

theorem elementaryGrammar_tau (useXor : Bool) (n : Nat) :
    (elementaryGrammar n).typedThickness (elementaryObserver useXor) =
      elementaryCost useXor n := by
  let g := elementaryGrammar n
  let a := elementaryObserver useXor
  apply le_antisymm
  · unfold RTG.typedThickness
    apply Finset.sup_le
    intro p hp
    obtain ⟨_,_,he,hm⟩ := minimumSize_attains ((g.mem_realizedPairs a p).mp hp)
    rw [←he]
    cases ht : p.2
    · exact (hm _ ⟨elementaryGrammar_leaf_false _ _,by simp [a,ht]⟩).trans
        (by have := elementaryCost_mono useXor (Nat.zero_le n); cases useXor <;> exact this)
    · exact (hm _ ⟨elementaryGrammar_true_witness useXor n _ p.1.isLt,by rw [ht]; exact elementaryTrue_eval _ _⟩).trans
        ((elementaryTrue_nodes _ _).le.trans (elementaryCost_mono useXor (Nat.le_of_lt_succ p.1.isLt)))
  · let q : Fin (n+1) := ⟨n,by omega⟩
    have h : g.realizes a q true :=
      ⟨_,elementaryGrammar_true_witness useXor n n q.isLt,elementaryTrue_eval _ _⟩
    obtain ⟨u,hu,hue,hus⟩ := g.typedThickness_pair_attains a q true h
    exact (elementaryGrammar_true_lower useXor hu hue).trans hus

end P10
