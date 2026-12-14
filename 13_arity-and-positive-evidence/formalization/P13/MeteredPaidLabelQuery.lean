import P13.MeteredNativeMembership

/-! Native membership with a measured label comparator. This interface
is needed for the learned grammar's tuple-valued labels, so expensive
comparison of those names is not silently treated as integer equality.
The caller can supply any upper bound on the number of labels. -/
namespace P13.MCFG.QueryChart

open P11.FixedTyping P13.Lower P13.FiniteRuleChart P11.WordWork

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
variable (G : CountedMCFG A N) (w : Word A) (cmp : N→N→Work Bool)

local instance paidQueryWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def paidEntry (x y : Entry G w) : Work Bool :=
  let kx := key G w x
  let ky := key G w y
  let c := both (cmp kx.1 ky.1) (eqList eqWord kx.2 ky.2)
  ⟨c.value,c.steps+keyDebit (G.grammar.fan x.1)+keyDebit (G.grammar.fan y.1)⟩

variable (he : ∀ x y,(cmp x y).value=true ↔ x=y)

include he in
omit [DecidableEq N] [Fintype N] in
theorem paidEntry_exact (x y : Entry G w) : (paidEntry G w cmp x y).value=true ↔ x=y := by
  rw [←(key_inj G w).eq_iff]
  simp only [paidEntry,both,Bool.and_eq_true,he,eqList_exact _ eqWord_spec,Prod.ext_iff]

omit [Fintype N] in
theorem paidEntry_charge (x y : Entry G w) (k : ℕ) (h : (cmp x.1 y.1).steps≤k) :
    (paidEntry G w cmp x y).steps≤(eqEntry G w x y).steps+k := by
  unfold paidEntry eqEntry both eqAtom
  dsimp only
  change (cmp x.1 y.1).steps+_+1+_+_≤_
  omega

omit [Fintype N] in
theorem paidEntry_steps (x y : Entry G w) (f k : ℕ) (hf : ∀ Z,G.grammar.fan Z≤f)
    (hc : ∀ a b,(cmp a b).steps≤k) :
    (paidEntry G w cmp x y).steps≤entryBudget f w.length+k :=
  (paidEntry_charge G w cmp x y k (hc _ _)).trans (Nat.add_le_add_right (eqEntry_steps G w x y f hf) k)

def paidClause (x y : Clause G w) : Work Bool :=
  both (paidEntry G w cmp x.head y.head) (eqList (paidEntry G w cmp) x.inputs y.inputs)

include he in
omit [DecidableEq N] [Fintype N] in
theorem paidClause_exact (x y : Clause G w) :
    (paidClause G w cmp x y).value=true ↔ x=y := by
  cases x
  cases y
  simp only [paidClause,both,Bool.and_eq_true,paidEntry_exact G w cmp he,
    eqList_exact _ (paidEntry_exact G w cmp he),FiniteRuleChart.Rule.mk.injEq]

def paidClauseBudget (f n R k : ℕ) := 2+entryBudget f n+k+R*(entryBudget f n+k+1)

omit [Fintype N] in
theorem paidClause_steps (x y : Clause G w) (f R k : ℕ) (hf : ∀ Z,G.grammar.fan Z≤f)
    (hc : ∀ a b,(cmp a b).steps≤k) (hr : x.inputs.length≤R) :
    (paidClause G w cmp x y).steps≤paidClauseBudget f w.length R k := by
  have h := paidEntry_steps G w cmp x.head y.head f k hf hc
  have hl := eqList_steps (paidEntry G w cmp) (xs:=x.inputs) (ys:=y.inputs) (entryBudget f w.length+k)
      (fun x _ y _ => paidEntry_steps G w cmp x y f k hf hc)
  have hm := Nat.mul_le_mul_right (entryBudget f w.length+k+1) hr
  unfold paidClause paidClauseBudget both
  dsimp only
  omega

abbrev GRules := List (P13.MCFG.FanOne.RuleId G.grammar)

def paidMaterialize (rs : GRules G) : Work (List (Clause G w)) :=
  (buildRaw G w rs).thenDo (P13.MeteredDedup.dedup (paidClause G w cmp))

include he in
omit [Fintype N] in
theorem paidMaterialize_exact (rs : GRules G) (hr : ∀ r,r∈rs ↔ r∈G.ruleTable) :
    (paidMaterialize G w cmp rs).value.toFinset=table G w := by
  ext q
  rw [List.mem_toFinset,paidMaterialize,Work.thenDo,P13.MeteredDedup.mem_same _ (paidClause_exact G w cmp he)]
  exact raw_exact G w rs hr q

include he in
omit [DecidableEq N] [Fintype N] in
theorem paidMaterialize_nodup (rs : GRules G) : (paidMaterialize G w cmp rs).value.Nodup :=
  P13.MeteredDedup.nodup _ (paidClause_exact G w cmp he) _

def paidMaterializeBudget (g n f R k : ℕ) :=
  2+g*(buildRuleBudget g n f R+rosterChoices n f R+1)+
    P13.MeteredDedup.debit (g*rosterChoices n f R) (paidClauseBudget f n R k)

include he in
theorem paidMaterialize_steps (rs : GRules G) (hN : rs.Nodup) (hr : ∀ r,r∈rs ↔ r∈G.ruleTable)
    (f R k : ℕ) (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R)
    (hc : ∀ a b,(cmp a b).steps≤k) :
    (paidMaterialize G w cmp rs).steps≤paidMaterializeBudget G.g w.length f R k := by
  have hRoster : rs.length≤G.g := by
    classical
    rw [←List.toFinset_card_of_nodup hN]
    have he : rs.toFinset=G.ruleTable := by ext r; rw [List.mem_toFinset,hr]
    rw [he]
    exact original_rules_le G
  let Q := rosterChoices w.length f R
  let L := buildRuleBudget G.g w.length f R
  let C := paidClauseBudget f w.length R k
  obtain ⟨hB,hL⟩ := flatMap_bounds (buildRule G w) rs L Q
    (fun r hm => buildRule_bounds G w r ((hr r).mp hm) f R hf hR)
  let xs := (buildRaw G w rs).value
  have hx : xs.length≤G.g*Q := hL.trans (Nat.mul_le_mul_right _ hRoster)
  have hEq (x : Clause G w) (hx : x∈xs) (y : Clause G w) (_ : y∈xs) : (paidClause G w cmp x y).steps≤C :=
    paidClause_steps G w cmp x y f R k hf hc (emitted_rank G w ((raw_exact G w rs hr x).mp hx) hR)
  have hD := P13.MeteredDedup.work_le (paidClause G w cmp) (paidClause_exact G w cmp he) xs C hEq
  have hM : P13.MeteredDedup.debit xs.length C≤P13.MeteredDedup.debit (G.g*Q) C := by
    unfold P13.MeteredDedup.debit
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hx)) _
  have hB' : (buildRaw G w rs).steps≤1+G.g*(L+Q+1) :=
    hB.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hRoster) 1)
  change (buildRaw G w rs).steps+(P13.MeteredDedup.dedup (paidClause G w cmp) xs).steps+1≤_
  have hCombined := Nat.add_le_add_right (Nat.add_le_add hB' (hD.trans hM)) 1
  change _≤(1+G.g*(L+Q+1))+P13.MeteredDedup.debit (G.g*Q) C+1 at hCombined
  unfold paidMaterializeBudget
  change _≤2+G.g*(L+Q+1)+P13.MeteredDedup.debit (G.g*Q) C
  omega

def paidQuery (rs : GRules G) (f numLabels : ℕ) (e : Bool) : Work Bool :=
  if hw : w=1 then ⟨e,1⟩ else
    (paidMaterialize G w cmp rs).thenDo (fun asg =>
      let sat := Weighted.run (paidEntry G w cmp) asg (chartFuel numLabels w.length f)
      let hit := sat.thenDo (fun D => Weighted.scan (paidEntry G w cmp) D (rootEntry G w hw))
      ⟨hit.value,hit.steps+setupBudget numLabels w.length f⟩)

include he in
theorem paidQuery_correct (rs : GRules G) (hr : ∀ r,r∈rs ↔ r∈G.ruleTable)
    (f n : ℕ) (hf : ∀ X,G.grammar.fan X≤f) (hn : Fintype.card N≤n) (e : Bool) :
    (paidQuery G w cmp rs f n e).value=true ↔ w∈G.lang ∨ (w=1 ∧ e=true) := by
  apply Iff.trans _ (correctWithEmpty G w e)
  unfold paidQuery acceptsWithEmpty
  by_cases hw : w=1
  · simp [hw]
  · simp only [dif_neg hw,if_neg hw,Work.thenDo,Weighted.scan_value _ (paidEntry_exact G w cmp he),
      Weighted.run_value _ (paidEntry_exact G w cmp he),Metered.scan_exact,←List.mem_toFinset,
      Metered.runList_eq,paidMaterialize_exact G w cmp he rs hr]
    unfold accepts
    rw [dif_neg hw]
    simp only [decideDerivable,decide_eq_true_eq]
    have hU : ∀ r∈table G w,r.head∈chartSpace G w := fun _ _ => Finset.mem_univ _
    have hF := (fuel_covers G w f hf).trans (Nat.mul_le_mul_right _ hn)
    exact ⟨fun hp => limited_complete (chartSpace G w) (table G w) hU (run_sound _ _ _ hp),
      fun hp => (run_mono (table G w) hF) hp⟩

def paidRunBudget (g n f R k ell : ℕ) :=
  (1+chartFuel ell n f*(2+g*rosterChoices n f R*((R+1)*(chartFuel ell n f+2)+3))+
    (chartFuel ell n f+1))*(entryBudget f n+k+1)+1

include he in
theorem paidQuery_steps (roster : GRules G) (hn : roster.Nodup)
    (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) (f R k ell : ℕ)
    (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) (hLabel : Fintype.card N≤ell)
    (hc : ∀ a b,(cmp a b).steps≤k) (e : Bool) :
    (paidQuery G w cmp roster f ell e).steps≤paidMaterializeBudget G.g w.length f R k+
      (paidRunBudget G.g w.length f R k ell+setupBudget ell w.length f)+1 := by
  unfold paidQuery
  by_cases hw : w=1
  · rw [dif_pos hw]
    change 1≤_
    omega
  · rw [dif_neg hw]
    let rs := (paidMaterialize G w cmp roster).value
    let U := chartFuel ell w.length f
    let Q := rosterChoices w.length f R
    let E := entryBudget f w.length+k
    have hRs : rs.toFinset=table G w := paidMaterialize_exact G w cmp he roster hr
    have hRn := paidMaterialize_nodup G w cmp he roster
    have hU : ∀ r∈rs,r.head∈chartSpace G w := fun _ _ => Finset.mem_univ _
    have hRL : ∀ r∈rs,r.inputs.length≤R := fun r h => emitted_rank G w
      (hRs ▸ List.mem_toFinset.mpr h) hR
    have hF := (fuel_covers G w f hf).trans (Nat.mul_le_mul_right _ hLabel)
    have hRsLen : rs.length≤G.g*Q := by
      rw [←List.toFinset_card_of_nodup hRn,hRs]
      simpa only [Q,rosterChoices,pieceBudget,←pow_mul,Nat.mul_assoc] using table_count G w f R hf hR
    let ch := Weighted.run (paidEntry G w cmp) rs U
    have hCh : ch.steps≤(Metered.runList rs U).steps*(E+1) :=
      Weighted.run_scale _ (paidEntry_exact G w cmp he) rs U E (fun x y => paidEntry_steps G w cmp x y f k hf hc)
    have hBase := Metered.runList_charge (chartSpace G w) rs R hU hRL U
    have hB : (Metered.runList rs U).steps≤1+U*(2+G.g*Q*((R+1)*(U+2)+3)) := by
      apply hBase.trans
      have hp : (R+1)*((chartSpace G w).card+2)+3≤(R+1)*(U+2)+3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hF 2)) 3
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul hRsLen hp) 2)) 1
    have hN : ch.value.Nodup := by
      change (Weighted.run (paidEntry G w cmp) rs U).value.Nodup
      rw [Weighted.run_value _ (paidEntry_exact G w cmp he)]
      exact Metered.runList_nodup rs U
    have hD : ch.value.length≤U := by
      rw [←List.toFinset_card_of_nodup hN]
      apply le_trans _ hF
      apply Finset.card_le_card
      change (Weighted.run (paidEntry G w cmp) rs U).value.toFinset⊆chartSpace G w
      rw [Weighted.run_value _ (paidEntry_exact G w cmp he),Metered.runList_eq]
      exact run_subset _ _ (fun r hr => hU r (List.mem_toFinset.mp hr)) U
    have hScan := Weighted.scan_scale (paidEntry G w cmp) ch.value (rootEntry G w hw) E
      (fun x y => paidEntry_steps G w cmp x y f k hf hc)
    rw [Metered.scan_charge] at hScan
    have hS := hScan.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hD 1))
    have hAsm := paidMaterialize_steps G w cmp he roster hn hr f R k hf hR hc
    change (paidMaterialize G w cmp roster).steps+(ch.steps+(Weighted.scan (paidEntry G w cmp) ch.value
      (rootEntry G w hw)).steps+1+setupBudget ell w.length f)+1≤_
    apply Nat.add_le_add_right _ 1
    apply Nat.add_le_add hAsm
    apply Nat.add_le_add_right _ _
    unfold paidRunBudget
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (hCh.trans (Nat.mul_le_mul_right _ hB)) hS) 1

end P13.MCFG.QueryChart
