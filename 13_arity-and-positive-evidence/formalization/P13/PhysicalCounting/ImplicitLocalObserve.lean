import P13.PhysicalCounting.ImplicitActiveChoices
import P13.PhysicalCounting.FiniteRoutineSwitch
import P13.PhysicalCounting.ImplicitGraphObservation
import P13.PhysicalCounting.ImplicitControlRead

/-! Observe the real tape symbol and the original work bit, and use
their finite tags to enter the verified choice checker. This is a
prepared source: the active ordinal has already been unpacked to
the protected source fields. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value symbolPC)

def bitChoiceMenu {q c : ℕ} (M : Program q c) (s : Fin q) (obs : InputSymbol) : List AlignedRoutine :=
  [activeChoiceCompare M s obs false,activeChoiceCompare M s obs true]

def bitChoiceTag (pc : Fin (WideBitSize localWordCols)) : Fin 2 :=
  finTwoEquiv.symm (bitForWrite localWordCols pc)

def observedBitChoice {q c : ℕ} (M : Program q c) (s : Fin q) (obs : InputSymbol) : AlignedRoutine :=
  prepareLocalChoice.thenCall (taggedRoutineSwitch (wideBit localWordCols)
    (wideBitExit localWordCols) (bitChoiceMenu M s obs) bitChoiceTag)

private theorem bit_choice_menu_get {q c : ℕ} (M : Program q c) (s : Fin q) (obs : InputSymbol) (f : Bool) :
    (bitChoiceMenu M s obs).get (finTwoEquiv.symm f)=activeChoiceCompare M s obs f := by
  cases f <;> rfl

set_option maxHeartbeats 1700000 in
theorem observed_bit_choice_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1)))
    (z : Fin (P11.Complexity.WorkTape.size q N k)) (hBank : OriginalActiveBank ws s I J w z.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    FixedChoicePost (observedBitChoice M s (readInput x I)) x i b t ws
      (fun ys => OriginalActiveBank ys s I J w z.val ∧ LocalCallerFrame ws ys)
      (packedArcBit M x (activeRank s I J w) z) := by
  obtain ⟨tA,a,d,hA,hDataA,hLenA,hLA,hRA,hOrig,hBit,hKeepA⟩ :=
    prepare_local_choice_first x i b t ws s I J w z.val hBank hL hRows hR
  obtain ⟨as,tB,cB,_,hS,hE,hDataB,hLenB,_,hWord,hKeep,hFrame⟩ :=
    wide_bit_first localWordCols x i b tA a J.val hBit.lowZero hBit.bitAddress hBit.maskSeed hBit.quotientZero
      hBit.lowOne hBit.wordCopy (J.isLt.trans_le hBit.width) hLA hDataA (by rwa [hLenA])
  let f := w.val.testBit J.val
  let pc : Fin (WideBitSize localWordCols) := rightPC (backPC (Fin.last (localWordCols 5).val) f)
  have hPc : wideBitEnd localWordCols i b tB f=alignedAt pc i (b+1) tB := by
    simp [wideBitEnd,probeBackward,alignedAt,mapConfig,pc,Nat.add_sub_cancel]
  change FirstExit _ x _ _ as (wideBitEnd localWordCols i b tB ((value (column (localWordCols 7) a)).testBit J.val)) at hE
  rw [hBit.word,hPc] at hE
  have hTag : bitChoiceTag pc=finTwoEquiv.symm f := by
    simp [pc,bitChoiceTag,bitForWrite,rightPC,probeFlag_back]
  have hOrigB := hOrig.transport
    (fun j hj => congrArg value (hKeep j (original_stable j hj).1))
  have hLB : tB b=marker := (hFrame _ (.inl le_rfl)).trans hLA
  have hRB : tB (b+1+128*cB.length)=marker := by
    rw [hLenB,hLenA,hFrame _ (.inr (by rw [hLenA]; omega)),hRA]
  obtain ⟨u,out,db,hC,hData,hLen,hLeft,hRight,hVal,hOut⟩ :=
    active_choice_compare_first M x i b tB cB s I J w z hOrigB hLB hDataB hRB
  let jobs := bitChoiceMenu M s (readInput x I)
  have hC' : AlignedRun (jobs.get (bitChoiceTag pc)) x i (b+1) (b+1+128*a.length) db tB u := by
    rw [hTag,show jobs.get (finTwoEquiv.symm f)=_ from bit_choice_menu_get _ _ _ _]
    rw [hLenB] at hC
    exact hC
  have hAll := tagged_routine_switch_first (wideBit localWordCols) (wideBitExit localWordCols) jobs bitChoiceTag
    x i (b+1) tA tB u pc as db hE hS hC'
  have hLen' := hLenB.trans hLenA
  rw [hLenA] at hAll
  rw [hLen'] at hRight
  exact ⟨u,out,_,hA.then hAll,hData,hLen.trans hLen',hLeft,hRight,hVal,
    ⟨hOut.1,(hKeepA.trans (fun j hj _ => congrArg value (hKeep j (high_not_word j hj)))).trans hOut.2⟩⟩

abbrev originalObservationScratch : Fin 128 := 29

def inputChoiceMenu {q c : ℕ} (M : Program q c) (s : Fin q) : List AlignedRoutine :=
  [observedBitChoice M s .leftEnd,observedBitChoice M s (.bit false),
   observedBitChoice M s (.bit true),observedBitChoice M s .rightEnd]

def observedInputChoice {q c : ℕ} (M : Program q c) (s : Fin q) : AlignedRoutine :=
  taggedRoutineSwitch (taggedObservation initZero savedLocalInput originalObservationScratch)
    taggedObservationExit (inputChoiceMenu M s) taggedObservationTag

private theorem input_choice_menu_get {q c : ℕ} (M : Program q c) (s : Fin q) (obs : InputSymbol) :
    (inputChoiceMenu M s).get (symbolPC obs)=observedBitChoice M s obs := by
  cases obs with
  | leftEnd => rfl
  | rightEnd => rfl
  | bit f => cases f <;> rfl

set_option maxHeartbeats 1700000 in
theorem observed_input_choice_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1)))
    (z : Fin (P11.Complexity.WorkTape.size q N k)) (hBank : OriginalActiveBank ws s I J w z.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    FixedChoicePost (observedInputChoice M s) x 0 b t ws
      (fun ys => OriginalActiveBank ys s I J w z.val ∧ LocalCallerFrame ws ys)
      (packedArcBit M x (activeRank s I J w) z) := by
  obtain ⟨tA,a,as,_,hS,hE,hDataA,hLenA,hLA,hRA,hKeep⟩ :=
    tagged_observation_first initZero savedLocalInput originalObservationScratch
      (by decide) x I 0 b t ws hBank.zero hBank.inputHead hL hRows hR
  have hBankA := hBank.transport (fun j hj => congrArg value (hKeep j (by
    intro he
    subst j
    exact (by decide : ¬OriginalField originalObservationScratch) hj)))
  obtain ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hVal,hOut⟩ :=
    observed_bit_choice_first M x 0 b tA a s I J w z hBankA hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRight
  have hRun : AlignedRun ((inputChoiceMenu M s).get
      (taggedObservationTag (taggedObservationPC (C:=128) (readInput x I))))
      x 0 (b+1) (b+1+128*ws.length) d tA u := by
    simpa only [tagged_observation_tag,input_choice_menu_get] using hB
  exact ⟨u,out,_,tagged_routine_switch_first _ _ _ _ x 0 (b+1) t tA u _ as d hE hS hRun,
    hData,hLen.trans hLenA,hLeft,hRight,hVal,
    ⟨hOut.1,LocalCallerFrame.trans (fun j hj _ => congrArg value (hKeep j (by
      intro e
      rw [e] at hj
      exact (by decide : ¬44≤originalObservationScratch.val) hj))) hOut.2⟩⟩

abbrev savedLocalControl : Fin 128 := 27
abbrev originalControlScratch : Fin 128 := 30

def controlChoiceMenu {q c : ℕ} (M : Program q c) : List AlignedRoutine :=
  List.ofFn (fun s : Fin (q+1) => if h : s.val<q then observedInputChoice M ⟨s.val,h⟩
    else constantGraphQuery false)

def controlChoiceTag {q c : ℕ} (M : Program q c) (pc : Fin (ControlReadSize q 128)) :
    Fin (controlChoiceMenu M).length :=
  Fin.cast (by simp [controlChoiceMenu]) ((controlReadTag pc).getD (Fin.last q))

def observedControlChoice {q c : ℕ} (M : Program q c) (hq : 0<q) : AlignedRoutine :=
  taggedRoutineSwitch (controlRead hq initZero savedLocalControl originalControlScratch)
    controlReadStop (controlChoiceMenu M) (controlChoiceTag M)

private theorem control_choice_menu_get {q c : ℕ} (M : Program q c) (hq : 0<q) (s : Fin q) :
    (controlChoiceMenu M).get (controlChoiceTag M (controlReadPC hq initZero originalControlScratch s)) =
      observedInputChoice M s := by
  rw [controlChoiceTag,control_read_tag,Option.getD_some]
  unfold controlChoiceMenu
  rw [List.get_ofFn]
  change (if h : s.val<q then observedInputChoice M ⟨s.val,h⟩ else constantGraphQuery false)=_
  rw [dif_pos s.isLt]

set_option maxHeartbeats 1700000 in
theorem observed_control_choice_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (hq : 0<q) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1)))
    (z : Fin (P11.Complexity.WorkTape.size q N k)) (hBank : OriginalActiveBank ws s I J w z.val)
    (hControl : bankNumbers ws savedLocalControl=s.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    FixedChoicePost (observedControlChoice M hq) x 0 b t ws
      (fun ys => OriginalActiveBank ys s I J w z.val ∧ LocalCallerFrame ws ys)
      (packedArcBit M x (activeRank s I J w) z) := by
  obtain ⟨tA,a,as,_,hE,hS,hDataA,hLenA,hLA,hRA,hKeep⟩ :=
    control_read_first hq initZero savedLocalControl originalControlScratch (by decide)
      x 0 b t ws s hBank.zero hControl hL hRows hR
  have hBankA := hBank.transport (fun j hj => congrArg value (hKeep j (by
    intro he
    subst j
    exact (by decide : ¬OriginalField originalControlScratch) hj)))
  obtain ⟨u,out,d,hB,hData,hLen,hLeft,hRight,hVal,hOut⟩ :=
    observed_input_choice_first M x b tA a s I J w z hBankA hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRight
  have hRun : AlignedRun ((controlChoiceMenu M).get
      (controlChoiceTag M (controlReadPC hq initZero originalControlScratch s)))
      x 0 (b+1) (b+1+128*ws.length) d tA u := by
    simpa only [control_choice_menu_get] using hB
  exact ⟨u,out,_,tagged_routine_switch_first _ _ _ _ x 0 (b+1) t tA u _ as d hE hS hRun,
    hData,hLen.trans hLenA,hLeft,hRight,hVal,
    ⟨hOut.1,LocalCallerFrame.trans (fun j hj _ => congrArg value (hKeep j (by
      intro e
      rw [e] at hj
      exact (by decide : ¬44≤originalControlScratch.val) hj))) hOut.2⟩⟩

end P13.Diagnostics.ReachabilityDFA
