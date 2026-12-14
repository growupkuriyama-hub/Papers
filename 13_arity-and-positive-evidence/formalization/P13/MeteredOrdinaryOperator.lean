import P13.MeteredCapDriver
import P13.MeteredOrdinaryRows
import P13.NativeLearnerExecution

/-! The capped ordinary operator, from the raw evidence list to the
exact query answer with an explicit polynomial debit. All row and
name bounds here come from that input list, not from a target. -/
namespace P13.MCFG.TupleLearning.NativeLearner.Metered

open P11.FixedTyping P11.WordWork P13.MCFG.QueryChart
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.Candidates.Metered
open P13.MCFG.MeteredCompilerRows
open scoped BigOperators

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance ordinaryOperatorWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def suppliedWords (bs : List (Word A)) : List (↑bs.toFinset : Set (Word A)) :=
  bs.attach.map (fun v => ⟨v.val,List.mem_toFinset.mpr v.property⟩)

theorem suppliedWords_full (bs : List (Word A)) (v : (↑bs.toFinset : Set (Word A))) :
    v∈suppliedWords bs := by
  unfold suppliedWords
  exact List.mem_map.mpr ⟨⟨v.val,List.mem_toFinset.mp v.property⟩,List.mem_attach _ _,rfl⟩

theorem suppliedWords_len (bs : List (Word A)) : (suppliedWords bs).length=bs.length := by
  simp [suppliedWords]

def rowCap (f r : ℕ) := 1+2*(f*r+f)

def ordinaryProgram (bs : List (Word A)) : RowProgram A f :=
  fun r src dst =>
    let q := ordinaryRows (d:=dst.val+1) (fan:=fun i => (src i).val+1) bs.toFinset
      (suppliedWords bs) (rowCap f r)
    ⟨q.value,q.steps+2*bs.length+1⟩

def ordinaryPoolSource (bs : List (Word A)) : RowSource A f :=
  fun r src dst => BlockTemplateSearch.rowTable (arity:=fun i => (src i).val+1)
    (d:=dst.val+1) bs.toFinset (rowCap f r)

theorem ordinaryProgram_exact (bs : List (Word A)) (r : ℕ) (src : Fin r→Fin f) (dst : Fin f)
    (q : Operation A r src dst) :
    q∈(ordinaryProgram bs r src dst).value ↔ q.val.body∈ordinaryPoolSource bs r src dst :=
  ordinaryRows_exact _ _ (suppliedWords_full bs) _ _

def ordinaryBounds (f B M : ℕ) : RowBounds where
  steps r := 2*B+1+∑ d∈Finset.range (f+1),ordinaryRowsBudget d r f B M (rowCap f r)
  count r := ((B+r*f+1)^(rowCap f r))^f
  symbols r := f*(rowCap f r*(M+1))

theorem ordinaryProgram_bounds (bs : List (Word A)) (B M : ℕ) (hb : bs.length≤B)
    (hM : ∀ w∈bs,w.length≤M) (r : ℕ) (src : Fin r→Fin f) (dst : Fin f) :
    (ordinaryProgram bs r src dst).steps≤(ordinaryBounds f B M).steps r ∧
      (ordinaryProgram bs r src dst).value.length≤(ordinaryBounds f B M).count r ∧
      ∀ p∈(ordinaryProgram bs r src dst).value,
        (List.ofFn p.val.body).flatten.length≤(ordinaryBounds f B M).symbols r := by
  let W := bs.toFinset
  let ps := suppliedWords bs
  let d := dst.val+1
  let cap := rowCap f r
  have hps : ∀ w∈ps,w.val.length≤M := fun w _ => hM _ (List.mem_toFinset.mp w.property)
  obtain ⟨hs,hl⟩ := ordinaryRows_steps (d:=d) (fan:=fun i => (src i).val+1) W ps f B M cap
    (fun j => (src j).isLt) ((suppliedWords_len bs).trans_le hb) hps
  have hSum := Finset.single_le_sum (f:=fun d => ordinaryRowsBudget d r f B M cap)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le dst.isLt))
  refine ⟨?_,?_,?_⟩
  · unfold ordinaryBounds
    change (ordinaryRows W ps cap).steps+2*bs.length+1≤2*B+1+
      ∑ i∈Finset.range (f+1),ordinaryRowsBudget i r f B M cap
    change ordinaryRowsBudget d r f B M cap≤∑ i∈Finset.range (f+1),ordinaryRowsBudget i r f B M cap at hSum
    have hB := Nat.mul_le_mul_left 2 hb
    omega
  · unfold ordinaryBounds
    exact hl.trans (Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) dst.isLt)
  · intro p hp
    have h := (ordinaryProgram_exact bs r src dst p).mp hp
    obtain ⟨code,hCode,hOut⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    have hC (i : Fin d) : (code i).length≤cap := (BlockTemplateSearch.codeTable_spec W cap code).mp hCode i
    have hLen (i : Fin d) : (p.val.body i).length≤cap*(M+1) := by
      have hh : (code i).flatMap (fun a => (expandBlock W a).value)=p.val.body i :=
        (expandBlock_flat W (code i)).trans (congrFun hOut i)
      have hX (x : BlockTemplateSearch.BlockToken W (fun i => (src i).val+1)) :
          (expandBlock W x).steps≤M+1 ∧ (expandBlock W x).value.length≤M+1 := by
        cases x with
        | inl a =>
          have hh := hM _ (List.mem_toFinset.mp a.property)
          exact ⟨Nat.add_le_add_right hh 1,by simpa [expandBlock] using hh.trans (Nat.le_succ M)⟩
        | inr a => simp [expandBlock]
      have h := (flatMap_bounds (expandBlock W) (code i) (M+1) (M+1) (fun a _ => hX a)).2
      rw [flatMap_value,hh] at h
      exact h.trans (Nat.mul_le_mul_right _ (hC i))
    unfold ordinaryBounds
    rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
    have hu : (∑ i : Fin d,(p.val.body i).length)≤∑ _ : Fin d,cap*(M+1) :=
      Finset.sum_le_sum (fun i _ => hLen i)
    have hd : (∑ i : Fin d,(p.val.body i).length)≤d*(cap*(M+1)) := by simpa using hu
    exact hd.trans (Nat.mul_le_mul_right _ dst.isLt)

theorem observedPool_count (K : List (Word A)) :
    (observedPool K).value.length≤mass K*poolPieces (mass K) :=
  (P13.MeteredDedup.length_le wordCmp _).trans (rawPool_bounds K).2

theorem observedPool_wordLength (K : List (Word A)) (w : Word A) (h : w∈(observedPool K).value) :
    w.length≤mass K :=
  rawPool_each K ((P13.MeteredDedup.mem_same _ wordCmp_exact _ _).mp h)

theorem observedPool_toFinset (K : List (Word A)) :
    (observedPool K).value.toFinset=pool K.toFinset := by
  ext w
  rw [List.mem_toFinset,observedPool_exact]

def ordinaryRun (s : PosWord A→ₙ* S) (K : List (Word A)) (hf : 0<f) (R : ℕ) (w : Word A) : Work Bool :=
  (observedPool K).thenDo (fun bs =>
    compileQuery bs K s ordinaryReduce hf (ordinaryProgram bs) R w)

theorem ordinaryRun_correct (s : PosWord A→ₙ* S) (K : List (Word A)) (hf : 0<f) (R : ℕ) (w : Word A) :
    (ordinaryRun s K hf R w).value=ordinaryAccepts hf s K.toFinset R w := by
  let bs := (observedPool K).value
  have h := compileQuery_correct bs K s ordinaryReduce hf (ordinaryProgram bs) R (ordinaryPoolSource bs)
    (ordinaryProgram_exact bs) w
  apply Bool.eq_iff_iff.mpr
  rw [ordinaryAccepts_correct]
  change (compileQuery bs K s ordinaryReduce hf (ordinaryProgram bs) R w).value=true ↔ _
  rw [h,List.mem_toFinset]
  unfold ordinary ordinaryPoolSource
  change w∈(compiled bs.toFinset s id K.toFinset hf
    (fun r src dst => BlockTemplateSearch.rowTable bs.toFinset (rowCap f r)) R).lang ∨ _ ↔ _
  change _ ↔ w∈(compiled (pool K.toFinset) s id K.toFinset hf
    (fun r src dst => BlockTemplateSearch.rowTable (pool K.toFinset) (rowCap f r)) R).lang ∨ _
  exact or_congr (congrArg (fun X => w∈(compiled X s id K.toFinset hf
    (fun r src dst => BlockTemplateSearch.rowTable X (rowCap f r)) R).lang)
    (observedPool_toFinset K) |> Iff.of_eq) Iff.rfl

def queryDriverBudget (f R B L D N U V ell n : ℕ) :=
  let g := compilerSize f R B D V
  let k := labelBudget f L
  let qR := max 1 R
  packedBudget f R B D L N U V+(1+D*2)+
    (paidMaterializeBudget g n f qR k+(paidRunBudget g n f qR k ell+setupBudget ell n f)+1)+B+2

theorem queryDriverBudget_mono_label (f R B L D N U V n : ℕ) {ell E : ℕ} (h : ell≤E) :
    queryDriverBudget f R B L D N U V ell n≤queryDriverBudget f R B L D N U V E n := by
  unfold queryDriverBudget paidRunBudget setupBudget chartFuel
  dsimp only
  gcongr

def ordinaryRuntime (f R D n : ℕ) :=
  let B := D*poolPieces D+1
  let row := ordinaryBounds f B D
  let U := totalRankWork row f R B D D 1
  let V := totalRankCount row f R B
  poolBudget D+queryDriverBudget f R B D D 1 U V (labelCap f B) n+1

theorem ordinaryRun_steps (s : PosWord A→ₙ* S) (K : List (Word A)) (hf : 0<f) (R : ℕ) (w : Word A) :
    (ordinaryRun s K hf R w).steps≤ordinaryRuntime f R (mass K) w.length := by
  let bs := (observedPool K).value
  let D := mass K
  let B := D*poolPieces D+1
  let row := ordinaryBounds f B D
  have hb : bs.length≤B := (observedPool_count K).trans (Nat.le_succ _)
  have hB : 1≤B := Nat.succ_pos _
  have hM : ∀ v∈bs,v.length≤D := observedPool_wordLength K
  have hr := driver_bounded s ordinaryReduce bs K (ordinaryProgram bs) row R B D 1 hB hb hM
    (fun r _ src dst => ordinaryProgram_bounds bs B D hb hM r src dst) (fun _ _ _ _ => le_rfl)
  have h := compileQuery_steps bs K s ordinaryReduce hf (ordinaryProgram bs) R (ordinaryPoolSource bs)
    (ordinaryProgram_exact bs) (fun _ => rfl) B D 1 _ _ hr hb hM (fun w _ => le_rfl) w
  let U := totalRankWork row f R B D D 1
  let V := totalRankCount row f R B
  have hE : labelCap f bs.length≤labelCap f B :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) _)) _
  have h' := queryDriverBudget_mono_label f R B D D 1 U V w.length hE
  change _≤queryDriverBudget f R B D D 1 U V (labelCap f bs.length) w.length at h
  exact Nat.add_le_add_right (Nat.add_le_add (observedPool_steps K) (h.trans h')) 1

end P13.MCFG.TupleLearning.NativeLearner.Metered
