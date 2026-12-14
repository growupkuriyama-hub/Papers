import P13.MeteredOrdinaryOperator
import P13.MeteredReducedRows
import P13.MeteredBoundedInventory
import P13.NativeReducedInventory

/-! The capped reduced test operator after fixing the bounded block
cover and its recognizer. It charges enumeration of the bounded
name inventory and the measured whole-word collector. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork P13.MCFG.QueryChart
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.Candidates.Metered
open P13.MCFG.MeteredCompilerRows P13.Collect P13.Collect.BoundedWordEnumeration.Metered
open scoped BigOperators

variable {A S : Type*} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S] {f : ℕ}

local instance reducedOperatorWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def reducedProgram (alphabet : List A) : RowProgram A f :=
  fun _ src dst => reducedRows src dst alphabet

omit [Semigroup S] [DecidableEq S] [Fintype S] in
theorem reducedProgram_exact (alphabet : List A) (h : ∀ a,a∈alphabet)
    (r : ℕ) (src : Fin r→Fin f) (dst : Fin f) (p : Operation A r src dst) :
    p∈(reducedProgram alphabet r src dst).value ↔ p.val.body∈reducedSource r src dst :=
  reducedRows_exact src dst alphabet h p

def reducedBounds (f α : ℕ) : RowBounds where
  steps r := ∑ d∈Finset.range (f+1),redBudget d r f α
  count r := ((α+r*f+1)^(max 1 (f*r)))^f
  symbols r := f*max 1 (f*r)

theorem reducedProgram_bounds (alphabet : List A) (α : ℕ) (hα : alphabet.length≤α)
    (h : ∀ a,a∈alphabet) (r : ℕ) (src : Fin r→Fin f) (dst : Fin f) :
    (reducedProgram alphabet r src dst).steps≤(reducedBounds f α).steps r ∧
      (reducedProgram alphabet r src dst).value.length≤(reducedBounds f α).count r ∧
      ∀ p∈(reducedProgram alphabet r src dst).value,
        (List.ofFn p.val.body).flatten.length≤(reducedBounds f α).symbols r := by
  let d := dst.val+1
  let cap := max 1 (f*r)
  let al := symbolAlphabet src alphabet
  let n := α+r*f
  let q := generate (d:=d) al cap (unitExpand src)
  have ha : al.length≤n := by
    simp only [al,symbolAlphabet,List.length_append,List.length_map,n,variables_length]
    have hFN : (∑ i : Fin r,(RedFan src) i)≤∑ _ : Fin r,f :=
      Finset.sum_le_sum (fun i _ => (src i).isLt)
    exact Nat.add_le_add hα (by simpa using hFN)
  have hcount : q.value.length≤((n+1)^cap)^d :=
    (generate_steps al n cap f 1 1 (unitExpand src) ha
      (by intros; exact ⟨le_rfl,le_rfl⟩) (fun j => (src j).isLt)).2
  refine ⟨?_,?_,?_⟩
  · have hLocal := reducedRows_steps src dst alphabet α hα
    exact hLocal.trans (Finset.single_le_sum (f:=fun d => redBudget d r f α)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le dst.isLt)))
  · change (P11.WordWork.filter (sparseCheck src dst) q.value).value.length≤_
    rw [filter_value]
    exact (List.length_filter_le ..).trans (hcount.trans
      (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) dst.isLt))
  · intro p hp
    have hGood := (reducedProgram_exact alphabet h r src dst p).mp hp
    unfold reducedSource at hGood
    have hC : ∀ i,(p.val.body i).length≤cap :=
      (TemplateEnumeration.rowTable_exact _ _).mp ((Finset.mem_filter.mp (Finset.mem_filter.mp hGood).1).1)
    unfold reducedBounds
    rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
    have hS : (∑ i : Fin d,(p.val.body i).length)≤∑ _ : Fin d,cap :=
      Finset.sum_le_sum (fun i _ => hC i)
    have hS' : (∑ i : Fin d,(p.val.body i).length)≤d*cap := by simpa using hS
    exact hS'.trans (Nat.mul_le_mul_right _ dst.isLt)

def normalizeBudget (_s : PosWord A→ₙ* S) (allowance n : ℕ) :=
  let c := blockLength A S
  let k := Fintype.card A^c
  n*(n+stepConstant c k allowance)+7*n+12*k+2

theorem collected_bound (s : PosWord A→ₙ* S) (allowance : ℕ) (w : Word A) (n : ℕ)
    (hn : w.length≤n) : (collectedReduce s allowance w).steps≤normalizeBudget s allowance n := by
  apply (normalizeMetered_le s allowance w).trans
  unfold normalizeBudget
  dsimp only
  gcongr

theorem collected_keep (s : PosWord A→ₙ* S) (allowance : ℕ) (w : Word A) :
    (collectedReduce s allowance w).value.length=w.length := by
  rw [collectedReduce_exact]
  exact (normalize_sound s w).length_eq.symm

def longestInput : List (Word A)→Work ℕ
  | [] => ⟨0,1⟩
  | w::ws =>
    let q := longestInput ws
    ⟨max w.length q.value,w.length+q.steps+2⟩

omit [Fintype A] in
theorem longestInput_exact (K : List (Word A)) :
    (longestInput K).value=maximumLength K.toFinset := by
  unfold maximumLength
  induction K with
  | nil => simp [longestInput]
  | cons w ws ih => simp [longestInput,ih,List.toFinset_cons,Finset.sup_insert]

omit [DecidableEq A] [Fintype A] in
theorem longestInput_steps (K : List (Word A)) : (longestInput K).steps≤1+2*mass K := by
  induction K with
  | nil => rfl
  | cons w ws ih =>
    change w.length+(longestInput ws).steps+2≤1+2*(w.length+1+mass ws)
    omega

omit [Fintype A] in
theorem longestInput_le (K : List (Word A)) : (longestInput K).value≤mass K := by
  rw [longestInput_exact,maximumLength]
  exact Finset.sup_le (fun w hw => member_length_le_mass (List.mem_toFinset.mp hw))

theorem invBudget_mono_len (m C N : ℕ) {n l : ℕ} (h : n≤l) :
    invBudget m C n N≤ invBudget m C l N := by
  unfold invBudget expCharge P13.MeteredDependent.debit P13.MeteredDedup.debit
  gcongr

def reducedRun (s : PosWord A→ₙ* S) (allowance : ℕ) (alphabet : List A)
    (blocks K : List (Word A)) (rec : Word A→Work Bool) (hf : 0<f) (R : ℕ) (w : Word A) : Work Bool :=
  (longestInput K).thenDo (fun n =>
    (boundedList blocks n rec).thenDo (fun bs =>
      compileQuery bs K s (collectedReduce s allowance) hf (reducedProgram alphabet) R w))

theorem reducedRun_correct (s : PosWord A→ₙ* S) (allowance : ℕ) (alphabet : List A) (ha : ∀ a,a∈alphabet)
    (blocks K : List (Word A)) (rec : Word A→Work Bool) (Reg : RegularExpression A)
    (hrec : ∀ w,(rec w).value=true ↔ w.toList∈Reg.matches') (hf : 0<f) (R : ℕ) (w : Word A) :
    (reducedRun s allowance alphabet blocks K rec hf R w).value=
      reducedAccepts (inventory blocks Reg (maximumLength K.toFinset)) hf s K.toFinset R w := by
  let bs := (boundedList blocks (longestInput K).value rec).value
  have hI : bs.toFinset=inventory blocks Reg (maximumLength K.toFinset) := by
    ext w
    rw [List.mem_toFinset,boundedList_mem,longestInput_exact,inventory,BoundedWordEnumeration.words_exact,
      BoundedWordEnumeration.words_exact,hrec,RegularExpression.rmatch_iff_matches']
  have hEq : (fun w => (collectedReduce s allowance w).value)=normalize s :=
    funext (collectedReduce_exact s allowance)
  have h := compileQuery_correct bs K s (collectedReduce s allowance) hf (reducedProgram alphabet)
    R reducedSource (reducedProgram_exact alphabet ha) w
  apply Bool.eq_iff_iff.mpr
  rw [reducedAccepts_correct]
  change (compileQuery bs K s (collectedReduce s allowance) hf (reducedProgram alphabet) R w).value=true ↔ _
  rw [h,hEq,hI,List.mem_toFinset]
  rfl

def reducedRuntime (s : PosWord A→ₙ* S) (allowance f R α m C D Q n : ℕ) :=
  let B := (D+1)^m+1
  let row := reducedBounds f α
  let T := max D (displayBudget f (row.symbols R+1) D)
  let N := normalizeBudget s allowance T
  let U := totalRankWork row f R B D D N
  let V := totalRankCount row f R B
  (1+2*D)+(invBudget m C D Q+queryDriverBudget f R B D D N U V (labelCap f B) n+1)+1

theorem reducedRun_steps (s : PosWord A→ₙ* S) (allowance : ℕ) (alphabet : List A) (ha : ∀ a,a∈alphabet)
    (blocks K : List (Word A)) (rec : Word A→Work Bool) (Q : ℕ)
    (hrec : ∀ w,w.length≤mass K → (rec w).steps≤Q) (hf : 0<f) (R : ℕ) (w : Word A) :
    (reducedRun s allowance alphabet blocks K rec hf R w).steps≤
      reducedRuntime s allowance f R alphabet.length blocks.length (blockMass blocks) (mass K) Q w.length := by
  let D := mass K
  let B := (D+1)^blocks.length+1
  let l := (longestInput K).value
  let bs := (boundedList blocks l rec).value
  let row := reducedBounds f alphabet.length
  let T := max D (displayBudget f (row.symbols R+1) D)
  let N := normalizeBudget s allowance T
  let U := totalRankWork row f R B D D N
  let V := totalRankCount row f R B
  have hCut : l≤D := longestInput_le K
  obtain ⟨hS,hC⟩ := boundedList_bounds blocks l rec Q (fun w hw => hrec w (hw.trans hCut))
  have hb : bs.length≤B :=
    hC.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hCut 1) _).trans (Nat.le_succ _))
  have hB : 1≤B := Nat.succ_pos _
  have hM (w : Word A) (h : w∈bs) : w.length≤D :=
    (((BoundedWordEnumeration.words_exact blocks l _ w).mp ((boundedList_mem blocks l rec w).mp h)).2.1).trans hCut
  have hR := driver_bounded s (collectedReduce s allowance) bs K (reducedProgram alphabet) row R B D N hB hb hM
    (fun r _ src dst => reducedProgram_bounds alphabet _ le_rfl ha r src dst) (by
      intro r hr u hu
      apply collected_bound s allowance u T
      refine hu.trans (le_trans ?_ (le_max_right ..))
      change displayBudget f (f*max 1 (f*r)+1) D≤displayBudget f (f*max 1 (f*R)+1) D
      unfold displayBudget
      gcongr)
  have ht := compileQuery_steps bs K s (collectedReduce s allowance) hf (reducedProgram alphabet) R
    reducedSource (reducedProgram_exact alphabet ha) (collected_keep s allowance) B D N U V hR hb hM
    (fun u hu => collected_bound s allowance u T (hu.trans (le_max_left ..))) w
  change _≤queryDriverBudget f R B D D N U V (labelCap f bs.length) w.length at ht
  have hE : labelCap f bs.length≤labelCap f B :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) _)) _
  have h' := queryDriverBudget_mono_label f R B D D N U V w.length hE
  exact Nat.add_le_add_right (Nat.add_le_add (longestInput_steps K)
    (Nat.add_le_add_right (Nat.add_le_add (hS.trans (invBudget_mono_len _ _ _ hCut)) (ht.trans h')) 1)) 1

end P13.MCFG.TupleLearning.NativeLearner.Metered
