import P13.MeteredArityText

/-! Instantiation of the exact measured prefix driver with concrete
operator/query budgets. The state does not grow beyond the evidence
prefix, including the first duplicate that triggers a rebuild. -/
namespace P13.OperatorTexts.Metered

open P11.FixedTyping P11.WordWork P11.TextLearner
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.Candidates.Metered
open P13.MCFG.TupleLearning.NativeLearner P13.MCFG.TupleLearning.NativeLearner.Metered
open P13.MCFG.MeteredCompilerRows P13.MCFG.QueryChart P13.Collect
open P13.Collect.BoundedWordEnumeration.Metered P13.Collect.ShapeRecognizer

local instance prefixOpWordEq {A : Type*} [DecidableEq A] : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

private theorem rowBudget_mono (d r f cap : ℕ) {B B' L L' : ℕ} (hB : B≤B') (hL : L≤L') :
    ordinaryRowsBudget d r f B L cap≤ordinaryRowsBudget d r f B' L' cap := by
  unfold ordinaryRowsBudget generateBudget candidateBudget
    P13.MeteredBoundedLists.debit P13.MeteredDependent.debit P13.MCFG.TemplateValidation.Metered.validationBudget
  gcongr

private theorem passingBudget_mono (r f d : ℕ) {B B' L L' M M' D D' N N' : ℕ}
    (hb : B≤B') (hL : L≤L') (hm : M≤M') (hd : D≤D') (hn : N≤N') :
    P13.MCFG.TupleLearning.Candidates.Metered.passingBudget r f d B L M D N≤P13.MCFG.TupleLearning.Candidates.Metered.passingBudget r f d B' L' M' D' N' := by
  unfold P13.MCFG.TupleLearning.Candidates.Metered.passingBudget nameBudget exteriorBudget
    P13.MeteredDependent.debit commonBudget displayBudget
  gcongr

private theorem queryDriver_mono (f R n : ℕ) {B B' L L' D D' N N' U U' V V' E E' : ℕ}
    (hb : B≤B') (hL : L≤L') (hd : D≤D') (hn : N≤N') (hu : U≤U') (hv : V≤V') (he : E≤E') :
    queryDriverBudget f R B L D N U V E n≤queryDriverBudget f R B' L' D' N' U' V' E' n := by
  unfold queryDriverBudget
  dsimp only
  unfold compilerSize labelCap packedBudget compiledRawBudget rosterBudget startsBudget
    P13.MeteredDedup.debit taggedBudget labelBudget ruleBound paidMaterializeBudget
    paidRunBudget setupBudget chartFuel buildRuleBudget testCost cacheBudget paidClauseBudget
  simp only [P13.MeteredDedup.debit]
  gcongr

private theorem driverWork_mono (f R : ℕ) (u v : RowBounds) {B B' M M' D D' N N' : ℕ}
    (hs : ∀ i,u.steps i≤v.steps i) (hc : ∀ i,u.count i≤v.count i) (hl : ∀ i,u.symbols i≤v.symbols i)
    (hb : B≤B') (hm : M≤M') (hd : D≤D') (hn : N≤N') :
    totalRankWork u f R B M D N≤totalRankWork v f R B' M' D' N' := by
  unfold totalRankWork oneRankWork rankBudget sortBudget sortCount nameCount slotWork
  gcongr
  all_goals first | exact hs _ | exact hc _ |
    apply passingBudget_mono _ _ _ hb (Nat.add_le_add_right (hl _) 1) hm hd hn

private theorem driverCount_mono (f R : ℕ) (u v : RowBounds) {B B' : ℕ}
    (hc : ∀ i,u.count i≤v.count i) (hb : B≤B') :
    totalRankCount u f R B≤totalRankCount v f R B' := by
  unfold totalRankCount oneRankCount sortCount nameCount
  gcongr
  exact hc _

theorem ordinaryRuntime_prefix_mono (f R n : ℕ) {D D' : ℕ} (h : D≤D') :
    ordinaryRuntime f R D n≤ordinaryRuntime f R D' n := by
  let B := D*poolPieces D+1
  let C := D'*poolPieces D'+1
  let u := ordinaryBounds f B D
  let v := ordinaryBounds f C D'
  have hb : B≤C := by
    unfold B C poolPieces
    gcongr
  have hS (i : ℕ) : u.steps i≤v.steps i := by
    change 2*B+1+_≤2*C+1+_
    gcongr
    exact rowBudget_mono _ _ _ _ hb h
  have hC (i : ℕ) : u.count i≤v.count i := by
    change ((B+i*f+1)^rowCap f i)^f≤((C+i*f+1)^rowCap f i)^f
    gcongr
  have hL (i : ℕ) : u.symbols i≤v.symbols i := by
    change f*(rowCap f i*(D+1))≤f*(rowCap f i*(D'+1))
    gcongr
  have hU := driverWork_mono f R u v hS hC hL hb h h (le_rfl : 1≤1)
  have hV := driverCount_mono f R u v hC hb
  have hE : labelCap f B≤labelCap f C := by unfold labelCap; gcongr
  have hp : poolBudget D≤poolBudget D' := by
    unfold poolBudget poolPieces poolEmit P13.MeteredDedup.debit
    simp only [poolPieces]
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add hp (queryDriver_mono f R n hb h h le_rfl hU hV hE)) 1

theorem fixedReducedRuntime_prefix_mono {A S : Type*} [Fintype A] [Semigroup S] [Fintype S]
    (s : PosWord A→ₙ* S) (allowance f R : ℕ) (alphabet : List A) (n : ℕ)
    {D D' : ℕ} (h : D≤D') :
    fixedReducedRuntime s allowance f R alphabet D n≤fixedReducedRuntime s allowance f R alphabet D' n := by
  let c := blockLength A S
  let k := Fintype.card A^c
  let blocks := shapeBlocks alphabet c k
  let gs := skeletons alphabet c k
  let row := reducedBounds f alphabet.length
  let B := (D+1)^blocks.length+1
  let C := (D'+1)^blocks.length+1
  let Q := fun D => gs.steps+shapeBudget c k gs.value.length D+1
  let N := fun D => normalizeBudget s allowance (max D (displayBudget f (row.symbols R+1) D))
  have hQ : Q D≤Q D' := Nat.add_le_add_right (Nat.add_le_add_left (shapeBudget_mono _ _ _ h) _) _
  have hN : N D≤N D' := by
    unfold N normalizeBudget displayBudget
    dsimp only
    gcongr
  have hb : B≤C := by unfold B C; gcongr
  have hU := driverWork_mono f R row row (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hb h h hN
  have hV := driverCount_mono f R row row (fun _ => le_rfl) hb
  have hE : labelCap f B≤labelCap f C := by unfold labelCap; gcongr
  have hp : invBudget blocks.length (blockMass blocks) D (Q D)≤ invBudget blocks.length (blockMass blocks) D' (Q D') := by
    unfold invBudget expCharge P13.MeteredDependent.debit P13.MeteredDedup.debit
    gcongr
  unfold fixedReducedRuntime reducedRuntime
  dsimp only
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 1)
    (Nat.add_le_add_right (Nat.add_le_add hp (queryDriver_mono f R n hb h h hN hU hV hE)) 1)) 1

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S]

theorem ordinary_prefix_bound (s : PosWord A→ₙ* S) {f : ℕ} (hf : 0<f) (R : ℕ)
    (ds : List (Word A)) (x : Word A) :
    let t := fun K w => ordinaryRun s K hf R w
    (update t (run t ds) x).steps≤ordinaryRuntime f R (mass ds) x.length+6+mass ds*(x.length+2) :=
  prefix_update_budget _ (ordinaryRuntime f R) (fun K w => ordinaryRun_steps s K hf R w)
    (fun h => ordinaryRuntime_prefix_mono _ _ _ h) ds x

theorem reduced_prefix_bound [Fintype A] [Fintype S] (s : PosWord A→ₙ* S) (allowance : ℕ)
    (alphabet : List A) (ha : ∀ a,a∈alphabet) {f : ℕ} (hf : 0<f) (R : ℕ)
    (ds : List (Word A)) (x : Word A) :
    let t := fun K w => fixedReducedRun s allowance alphabet K hf R w
    (update t (run t ds) x).steps≤
      fixedReducedRuntime s allowance f R alphabet (mass ds) x.length+6+mass ds*(x.length+2) :=
  prefix_update_budget _ (fixedReducedRuntime s allowance f R alphabet)
    (fun K w => fixedReducedRun_steps s allowance alphabet ha K hf R w)
    (fun h => fixedReducedRuntime_prefix_mono _ _ _ _ _ _ h) ds x

end P13.OperatorTexts.Metered
