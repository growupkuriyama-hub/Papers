import P13.PhysicalCounting.ImplicitChosenInstruction
import P13.PhysicalCounting.FixedChoiceScan

/-! Once the finite source control and actual input/work symbols are
known, the fixed finite choice set is checked by actual instructions.
Each choice gets fresh scratch from the same protected source and
target. An early successful choice prevents every later choice. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev savedLocalInput : Fin 128 := 24
abbrev savedLocalWork : Fin 128 := 25
abbrev savedLocalWord : Fin 128 := 26

def OriginalField (j : Fin 128) : Prop :=
  j=savedLocalInput ∨ j=savedLocalWork ∨ j=savedLocalWord ∨ j=initZero ∨ j=fjDivOneCol ∨
  j=implicitRadixInput ∨ j=implicitRadixWork ∨ j=implicitRadixTape ∨ j=implicitStateCount ∨
  j=implicitTargetState

instance (j : Fin 128) : Decidable (OriginalField j) := by
  unfold OriginalField
  infer_instance

structure OriginalActiveBank {q N k : ℕ} (ws : List (Row 128)) (_ : Fin q) (I : Fin (N+2))
    (J : Fin (k+1)) (word : Fin (2^(k+1))) (z : ℕ) : Prop where
  inputHead : bankNumbers ws savedLocalInput=I.val
  workHead : bankNumbers ws savedLocalWork=J.val
  workWord : bankNumbers ws savedLocalWord=word.val
  zero : bankNumbers ws initZero=0
  one : bankNumbers ws fjDivOneCol=1
  inputRadix : bankNumbers ws implicitRadixInput=N+2
  workRadix : bankNumbers ws implicitRadixWork=k+1
  tapeRadix : bankNumbers ws implicitRadixTape=2^(k+1)
  configurationCount : bankNumbers ws implicitStateCount=P11.Complexity.WorkTape.size q N k
  target : bankNumbers ws implicitTargetState=z

theorem OriginalActiveBank.transport {q N k : ℕ} {s : Fin q} {I : Fin (N+2)} {J : Fin (k+1)}
    {w : Fin (2^(k+1))} {z : ℕ} {ws out : List (Row 128)}
    (h : OriginalActiveBank ws s I J w z) (keep : ∀ j,OriginalField j→bankNumbers out j=bankNumbers ws j) :
    OriginalActiveBank out s I J w z := by
  constructor <;> first
    | exact (keep _ (by decide)).trans h.inputHead
    | exact (keep _ (by decide)).trans h.workHead
    | exact (keep _ (by decide)).trans h.workWord
    | exact (keep _ (by decide)).trans h.zero
    | exact (keep _ (by decide)).trans h.one
    | exact (keep _ (by decide)).trans h.inputRadix
    | exact (keep _ (by decide)).trans h.workRadix
    | exact (keep _ (by decide)).trans h.tapeRadix
    | exact (keep _ (by decide)).trans h.configurationCount
    | exact (keep _ (by decide)).trans h.target

theorem original_stable (j : Fin 128) (hj : OriginalField j) :
    selectedNextStable j := by
  unfold OriginalField at hj
  rcases hj with e|e|e|e|e|e|e|e|e|e <;> subst j <;>
    refine ⟨?_,by decide,by decide,by decide,by unfold candidatePreserved; decide⟩ <;>
    exact (fun ⟨i,ei⟩ => (by decide : ∀ i,localWordCols i≠_) i ei)

def choiceCopies : List (Fin 128×Fin 128) :=
  [(initZero,localWordCols 0),(savedLocalWork,localWordCols 1),(fjDivOneCol,localWordCols 2),
   (savedLocalWord,localWordCols 3),(initZero,localWordCols 5),(fjDivOneCol,localWordCols 6),
   (savedLocalWord,localWordCols 7),(fjDivOneCol,localHeadCols 0),(savedLocalInput,localHeadCols 1),
   (implicitRadixInput,localHeadCols 2),(savedLocalWork,localHeadCols 3),
   (implicitRadixWork,localHeadCols 4)]

def prepareLocalChoice : AlignedRoutine := copyRoutine initZero choiceCopies

private theorem choice_copy_keep (j : Fin 128) (hj : OriginalField j) : copyOrigin choiceCopies j=j := by
  unfold OriginalField at hj
  rcases hj with e|e|e|e|e|e|e|e|e|e <;> subst j <;> decide

set_option maxHeartbeats 1300000 in
theorem prepare_local_choice_first {q N k : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1))
    (w : Fin (2^(k+1))) (z : ℕ) (hBank : OriginalActiveBank ws s I J w z)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out d, AlignedRun prepareLocalChoice x i (b+1) (b+1+128*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      OriginalActiveBank out s I J w z ∧ LocalSourceBank out I J w z := by
  obtain ⟨u,hRun,hData,hLeft,hRight⟩ := copy_routine_first initZero choiceCopies x i b t ws hL hRows hR
  let out := runCopies choiceCopies ws
  have keep (a j : Fin 128) (h : copyOrigin choiceCopies a=j) : bankNumbers out a=bankNumbers ws j :=
    congrArg value ((runCopies_column choiceCopies ws a).trans (congrArg (fun r => column r ws) h))
  have hOut := hBank.transport (fun j hj => keep j j (choice_copy_keep j hj))
  have hFit : k+1<out.length := by
    have hP := column_value_fits implicitRadixTape out
    change bankNumbers out implicitRadixTape<2^out.length at hP
    rw [hOut.tapeRadix] at hP
    by_contra h
    exact (not_le_of_gt hP) (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  refine ⟨u,out,_,hRun,hData,runCopies_length _ _,hLeft,hRight,hOut,⟨?_,?_,?_,?_,?_,?_,?_,
    hFit.le,?_,?_,?_,?_,?_,hOut.zero,hOut.one,hOut.inputRadix,hOut.workRadix,hOut.tapeRadix,hOut.target⟩⟩
  · exact (keep (localWordCols 0) initZero (by decide)).trans hBank.zero
  · exact (keep (localWordCols 1) savedLocalWork (by decide)).trans hBank.workHead
  · exact (keep (localWordCols 2) fjDivOneCol (by decide)).trans hBank.one
  · exact (keep (localWordCols 5) initZero (by decide)).trans hBank.zero
  · exact (keep (localWordCols 6) fjDivOneCol (by decide)).trans hBank.one
  · have h3 : copyOrigin choiceCopies (localWordCols 3)=savedLocalWord := by decide
    have h7 : copyOrigin choiceCopies (localWordCols 7)=savedLocalWord := by decide
    change column (localWordCols 3) (runCopies choiceCopies ws)=column (localWordCols 7) (runCopies choiceCopies ws)
    rw [runCopies_column,runCopies_column,h3,h7]
  · exact (keep (localWordCols 7) savedLocalWord (by decide)).trans hBank.workWord
  · exact (keep (localHeadCols 0) fjDivOneCol (by decide)).trans hBank.one
  · exact (keep (localHeadCols 1) savedLocalInput (by decide)).trans hBank.inputHead
  · exact (keep (localHeadCols 2) implicitRadixInput (by decide)).trans hBank.inputRadix
  · exact (keep (localHeadCols 3) savedLocalWork (by decide)).trans hBank.workHead
  · exact (keep (localHeadCols 4) implicitRadixWork (by decide)).trans hBank.workRadix

def activeChoiceJobs {q c : ℕ} (M : Program q c) (s : Fin q) (obs : InputSymbol) (work : Bool) :
    List AlignedRoutine :=
  (List.finRange c).map (fun a => prepareLocalChoice.thenCall (chosenInstructionCompare (M.action s obs work a)))

def activeChoiceCompare {q c : ℕ} (M : Program q c) (s : Fin q) (obs : InputSymbol) (work : Bool) :=
  fixedChoiceScan (activeChoiceJobs M s obs work)

set_option maxHeartbeats 1600000 in
theorem active_choice_compare_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1)))
    (z : Fin (P11.Complexity.WorkTape.size q N k)) (hBank : OriginalActiveBank ws s I J w z.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    FixedChoicePost (activeChoiceCompare M s (readInput x I) (w.val.testBit J.val))
      x i b t ws (fun ys => OriginalActiveBank ys s I J w z.val)
      (packedArcBit M x (activeRank s I J w) z) := by
  let p := activeRank s I J w
  let job := fun a : Fin c =>
    prepareLocalChoice.thenCall (chosenInstructionCompare (M.action s (readInput x I) (w.val.testBit J.val) a))
  let bits := fun a : Fin c => decide (packedOrdinalStep M x p a=z)
  let jobs := (List.finRange c).map (fun a => (job a,bits a))
  have hJobs : jobs.map Prod.fst=activeChoiceJobs M s (readInput x I) (w.val.testBit J.val) := by
    simp only [jobs,activeChoiceJobs,List.map_map,Function.comp_def,job]
  have hBit : jobs.any Prod.snd=packedArcBit M x p z := by
    apply Bool.eq_iff_iff.mpr
    rw [packedArcBit_iff]
    simp [jobs,bits,List.any_eq_true,List.finRange,HasArc,p]
  rw [←hBit]
  change FixedChoicePost (fixedChoiceScan (activeChoiceJobs M s (readInput x I) (w.val.testBit J.val)))
    x i b t ws _ (jobs.any Prod.snd)
  rw [←hJobs]
  apply fixed_choice_scan_first x i b jobs _
    (fun _ hb => hb.zero) ?_ ?_ t ws hBank hL hRows hR
  · intro _ _ hb hKeep
    apply hb.transport
    intro j hj
    exact hKeep j (original_stable j hj).2.2.2.2.2.2.2.2
  · intro pair hm before rows hb hl hr hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨ta,ys,d,hA,hDataA,hLenA,hLA,hRA,hSaved,hLocal⟩ :=
      prepare_local_choice_first x i b before rows s I J w z.val hb hl hr hu
    have hSize := column_value_fits implicitStateCount ys
    change bankNumbers ys implicitStateCount<2^ys.length at hSize
    rw [hSaved.configurationCount] at hSize
    have hQ : q≤P11.Complexity.WorkTape.size q N k := by
      have hPos : 0<(N+2)*((k+1)*2^(k+1)) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      exact (Nat.le_mul_of_pos_right q hPos).trans (by unfold P11.Complexity.WorkTape.size; omega)
    obtain ⟨u,out,db,hB,hData,hLen,hLeft,hRight,hVal,hKeep⟩ :=
      chosen_instruction_compare_first M x i b ta ys s I J w a z.val hLocal
        (hQ.trans hSize.le) hSize.le hLA hDataA (by rwa [hLenA])
    rw [hLenA] at hB hRight
    refine ⟨u,out,_,hA.then hB,hData,hLen.trans hLenA,hLeft,hRight,?_,
      hSaved.transport (fun j hj => hKeep j (original_stable j hj))⟩
    simpa only [bits,Fin.ext_iff,decide_eq_true_eq,p] using hVal

end P13.Diagnostics.ReachabilityDFA
