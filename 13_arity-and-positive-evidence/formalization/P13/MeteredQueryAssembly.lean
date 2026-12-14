import P13.MeteredQueryInventory
import P13.MeteredClauseDedup
import P13.IntervalMergeShapeCosts

/-! Assemble the actual duplicate-free chart-rule table with a
polynomial debit in the original counted rule table and query size.
A roster is the explicit list representation of the given finite
rule table. The subsequent saturation debit is proved separately. -/
namespace P13.MCFG.QueryChart

open P11.FixedTyping P13.Lower P13.MCFG.FanOne P11.WordWork
open scoped BigOperators

variable {A N : Type*} [DecidableEq A] [DecidableEq N] [Fintype N]
variable (G : CountedMCFG A N) (w : Word A)
local instance : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

abbrev Clause := P13.FiniteRuleChart.Rule (Entry G w)

def buildRule (r : RuleId G.grammar) : Work (List (Clause G w)) :=
  let ps := inventoryPieces w
  let ws := inventoryWords w
  let en := enumerateChoice G w r ps.value
  let batch := emitBatch G w r ws.value
    (fun u => (inventoryWords_exact w ▸ spelledInventory_mem w u)) en.value
  ⟨batch.value,ps.steps+ws.steps+en.steps+batch.steps+2⟩

omit [Fintype N] in
theorem buildRule_exact (r : RuleId G.grammar) (q : Clause G w) :
    q∈(buildRule G w r).value ↔ q∈oneTable G w r := by
  unfold buildRule oneTable
  simp only [inventoryPieces_exact,inventoryWords_exact]
  rw [emitBatch_exact]
  constructor
  · rintro ⟨x,_,hX,rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX⟩⟩)
  · intro h
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp h
    exact ⟨x.val,enumerateChoice_mem G w r (allPieces w) (allPieces_complete w) x.val,
      (Finset.mem_filter.mp x.property).2,he.symm⟩

def pieceBudget (n : ℕ) := (n+1)^2
def rosterChoices (n f R : ℕ) := (pieceBudget n)^(f*R)
def testCost (g n f : ℕ) := 1+f*(4+g*(n+3)+pieceBudget n*(n+2))
def buildRuleBudget (g n f R : ℕ) :=
  pieceInventoryBudget n+(2+pieceBudget n*(2*n+6))+
    enumerateCost (pieceBudget n) f R+3+rosterChoices n f R*(testCost g n f+cacheBudget g n f R+2)

omit [DecidableEq A] [DecidableEq N] in
theorem rule_literal_len (r : RuleId G.grammar) (hr : r∈G.ruleTable) :
    (List.ofFn r.2.template.body).flatten.length≤G.g := by
  have h := Finset.single_le_sum (f:=ruleCost) (fun _ _ => Nat.zero_le _) hr
  have h' := P13.IntervalMerge.variable_letter_count (List.ofFn r.2.template.body).flatten
  have rh : (List.ofFn r.2.template.body).flatten.length≤ruleCost r := by
    unfold ruleCost
    omega
  exact rh.trans (h.trans ((Nat.le_add_left ..).trans (le_max_right ..)))

omit [DecidableEq N] in
theorem buildRule_bounds (r : RuleId G.grammar) (hr : r∈G.ruleTable) (f R : ℕ)
    (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (buildRule G w r).steps≤buildRuleBudget G.g w.length f R ∧
      (buildRule G w r).value.length≤rosterChoices w.length f R := by
  let B := pieceBudget w.length
  let I := spelledInventory w
  let T := testCost G.g w.length f
  let C := cacheBudget G.g w.length f R
  let s := enumerateChoice G w r (allPieces w)
  have hB : 1≤B := Nat.pow_pos (Nat.succ_pos _)
  have hR' := hR r.1 r.2 ((G.exactRules r).mp hr)
  have hLen : s.value.length≤rosterChoices w.length f R :=
    (enumerateChoice_len G w r (allPieces w) B f (allPieces_len w) hB hf).trans
      (Nat.pow_le_pow_right hB (Nat.mul_le_mul_left _ hR'))
  have hStep := enumerateChoice_charge G w r (allPieces w) B f R (allPieces_len w) hB hf hR'
  have check (x : Choice G w r) : (candidateCheck G w r x I).steps≤T := by
    have h := candidateCheck_budget G w r x I
      (fun u hu => inventory_length_le w ((spelledInventory_mem w u).mp hu))
    apply h.trans
    change _≤1+f*(4+G.g*(w.length+3)+B*(w.length+2))
    rw [show I.length=B from spelledInventory_len w]
    exact Nat.add_le_add_left (Nat.mul_le_mul (hf r.1) (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (rule_literal_len G r hr)) _) _)) _
  obtain ⟨hSteps,hEmitted⟩ := emitBatch_bounds G w r I (spelledInventory_mem w) s.value T C
    (cacheDebit_le G w r G.g f R hf hR' (rule_literal_len G r hr)) (fun x _ => check x)
  unfold buildRule
  simp only [inventoryPieces_exact,inventoryWords_exact]
  refine ⟨?_,hEmitted.trans hLen⟩
  have hM := Nat.mul_le_mul_right (T+C+2) hLen
  change s.steps≤enumerateCost B f R at hStep
  have hP := inventoryPieces_steps w
  have hI := inventoryWords_steps w
  change _≤2+B*(2*w.length+6) at hI
  change (inventoryPieces w).steps+(inventoryWords w).steps+s.steps+
    (emitBatch G w r I (spelledInventory_mem w) s.value).steps+2≤_
  change _≤pieceInventoryBudget w.length+(2+B*(2*w.length+6))+
    enumerateCost B f R+3+rosterChoices w.length f R*(T+C+2)
  omega

def buildRaw (roster : List (RuleId G.grammar)) : Work (List (Clause G w)) :=
  P11.WordWork.flatMap (buildRule G w) roster

omit [Fintype N] in
theorem raw_exact (roster : List (RuleId G.grammar))
    (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) (q : Clause G w) :
    q∈(buildRaw G w roster).value ↔ q∈table G w := by
  rw [buildRaw,flatMap_value,List.mem_flatMap,table,Finset.mem_biUnion]
  simp only [hr,buildRule_exact]

def materialize (roster : List (RuleId G.grammar)) : Work (List (Clause G w)) :=
  (buildRaw G w roster).thenDo (P13.MeteredDedup.dedup (eqClause G w))

omit [Fintype N] in
theorem materialize_exact (roster : List (RuleId G.grammar))
    (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) :
    (materialize G w roster).value.toFinset=table G w := by
  ext q
  rw [List.mem_toFinset,materialize,Work.thenDo,P13.MeteredDedup.mem_same _ (eqClause_exact G w)]
  exact raw_exact G w roster hr q

omit [Fintype N] in
theorem materialize_nodup (roster : List (RuleId G.grammar)) :
    (materialize G w roster).value.Nodup :=
  P13.MeteredDedup.nodup _ (eqClause_exact G w) _

def materializeBudget (g n f R : ℕ) :=
  2+g*(buildRuleBudget g n f R+rosterChoices n f R+1)+
    P13.MeteredDedup.debit (g*rosterChoices n f R)
      (2+entryBudget f n+R*(entryBudget f n+1))

theorem materialize_meter (roster : List (RuleId G.grammar)) (hN : roster.Nodup)
    (hr : ∀ r,r∈roster ↔ r∈G.ruleTable) (f R : ℕ)
    (hf : ∀ X,G.grammar.fan X≤f) (hR : G.RuleRankLE R) :
    (materialize G w roster).steps≤materializeBudget G.g w.length f R := by
  have hRoster : roster.length≤G.g := by
    classical
    rw [←List.toFinset_card_of_nodup hN]
    have he : roster.toFinset=G.ruleTable := by ext r; rw [List.mem_toFinset,hr]
    rw [he]
    exact original_rules_le G
  let Q := rosterChoices w.length f R
  let L := buildRuleBudget G.g w.length f R
  let C := 2+entryBudget f w.length+R*(entryBudget f w.length+1)
  obtain ⟨hB,hL⟩ := flatMap_bounds (buildRule G w) roster L Q
    (fun r h => buildRule_bounds G w r ((hr r).mp h) f R hf hR)
  let xs := (buildRaw G w roster).value
  have hx : xs.length≤G.g*Q := hL.trans (Nat.mul_le_mul_right _ hRoster)
  have hEq (x : Clause G w) (hx : x∈xs) (y : Clause G w) (hy : y∈xs) : (eqClause G w x y).steps≤C :=
    eqClause_steps G w x y R f (emitted_rank G w ((raw_exact G w roster hr x).mp hx) hR) hf
  have hD := P13.MeteredDedup.work_le (eqClause G w) (eqClause_exact G w) xs C hEq
  have hM : P13.MeteredDedup.debit xs.length C≤P13.MeteredDedup.debit (G.g*Q) C := by
    unfold P13.MeteredDedup.debit
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hx)) _
  have hB' : (buildRaw G w roster).steps≤1+G.g*(L+Q+1) :=
    hB.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hRoster) 1)
  change (buildRaw G w roster).steps+(P13.MeteredDedup.dedup (eqClause G w) xs).steps+1≤_
  have hCombined := Nat.add_le_add_right (Nat.add_le_add hB' (hD.trans hM)) 1
  change _≤(1+G.g*(L+Q+1))+P13.MeteredDedup.debit (G.g*Q) C+1 at hCombined
  unfold materializeBudget
  change _≤2+G.g*(L+Q+1)+P13.MeteredDedup.debit (G.g*Q) C
  omega

end P13.MCFG.QueryChart
