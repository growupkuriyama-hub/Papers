import P13.PhysicalCounting.VirtualMachineStep
import P13.PhysicalCounting.ImplicitControlRead
import P13.PhysicalCounting.ImplicitGraphObservation

/-! Read one finite tag from physical tape and call the matching
continuation. The apparent tests of a machine's control, work bit
and input are ordinary finite-control dispatches on verified tape
observations. The three readers leave the saved banks intact. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value symbolPC)

def Saved (a b : List (Row 128)) : Prop :=
  ∀ j : Fin 128,44≤j.val → bankNumbers b j=bankNumbers a j

theorem Saved.trans {a b c : List (Row 128)} (h : Saved a b) (g : Saved b c) : Saved a c :=
  fun j hj => (g j hj).trans (h j hj)

def Ready (b W : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) : Prop :=
  Rows t (b+1) ws ∧ ws.length=W ∧ t b=marker ∧ t (b+1+128*W)=marker

theorem Ready.rightWidth {b W : ℕ} {t : ℕ→Symbol} {ws : List (Row 128)} (h : Ready b W t ws) :
    t (b+1+128*ws.length)=marker := by rw [h.2.1]; exact h.2.2.2

def RunBank {N : ℕ} (A : AlignedRoutine) (x : Fin N→Bool) (i : Fin (N+2)) (b W : ℕ)
    (t : ℕ→Symbol) (post : List (Row 128)→Prop) : Prop :=
  ∃ u result debit, AlignedRun A x i (b+1) (b+1+128*W) debit t u ∧ Ready b W u result ∧ post result

theorem RunBank.thenCall {N b W : ℕ} {A B : AlignedRoutine} {x : Fin N→Bool} {i : Fin (N+2)}
    {t : ℕ→Symbol} {P Q : List (Row 128)→Prop}
    (hA : RunBank A x i b W t P)
    (hB : ∀ u out, Ready b W u out → P out → RunBank B x i b W u Q) :
    RunBank (A.thenCall B) x i b W t Q := by
  obtain ⟨u,out,_,ha,hr,hp⟩ := hA
  obtain ⟨v,result,_,hb,hs,hq⟩ := hB u out hr hp
  exact ⟨v,result,_,ha.then hb,hs,hq⟩

def slotMenu {q : ℕ} (jobs : Fin q→AlignedRoutine) : List AlignedRoutine :=
  List.ofFn (fun s : Fin (q+1) => if h : s.val<q then jobs ⟨s.val,h⟩ else .skip)

def slotTag {q : ℕ} (jobs : Fin q→AlignedRoutine) (pc : Fin (ControlReadSize q 128)) :
    Fin (slotMenu jobs).length := Fin.cast (by simp [slotMenu]) ((controlReadTag pc).getD (Fin.last q))

def readControlCall {q : ℕ} (hq : 0<q) (slot : Fin 128) (jobs : Fin q→AlignedRoutine) : AlignedRoutine :=
  taggedRoutineSwitch (controlRead hq initZero slot 19) controlReadStop (slotMenu jobs) (slotTag jobs)

private theorem slot_menu_exact {q : ℕ} (hq : 0<q) (s : Fin q) (jobs : Fin q→AlignedRoutine) :
    (slotMenu jobs).get (slotTag jobs (controlReadPC hq (C:=128) initZero 19 s))=jobs s := by
  rw [slotTag,control_read_tag,Option.getD_some]
  unfold slotMenu
  rw [List.get_ofFn]
  exact dif_pos s.isLt

theorem read_control_call_first {q N b W : ℕ} (hq : 0<q) (slot : Fin 128)
    (jobs : Fin q→AlignedRoutine) (s : Fin q) (x : Fin N→Bool) (i : Fin (N+2))
    (t : ℕ→Symbol) (ws : List (Row 128)) (hReady : Ready b W t ws)
    (h0 : bankNumbers ws initZero=0) (hp : bankNumbers ws slot=s.val)
    (post : List (Row 128)→Prop)
    (hJob : ∀ u out, Ready b W u out → Saved ws out → RunBank (jobs s) x i b W u post) :
    RunBank (readControlCall hq slot jobs) x i b W t post := by
  obtain ⟨u,out,as,_,hA,hS,hw,hl,hU,hR,hKeep⟩ :=
    control_read_first hq initZero slot 19 (by decide) x i b t ws s h0 hp hReady.2.2.1 hReady.1 hReady.rightWidth
  rw [hReady.2.1] at hS hR
  have hSave : Saved ws out := fun j hj => congrArg value (hKeep j (by intro h; rw [h] at hj; omega))
  obtain ⟨v,result,debit,hB,hV,hPost⟩ := hJob u out ⟨hw,hl.trans hReady.2.1,hU,hR⟩ hSave
  have hB' : AlignedRun ((slotMenu jobs).get (slotTag jobs (controlReadPC hq (C:=128) initZero 19 s)))
      x i (b+1) (b+1+128*W) debit u v := by rwa [slot_menu_exact]
  exact ⟨v,result,_,tagged_routine_switch_first _ _ _ _ x i (b+1) t u v _ as debit hA hS hB',hV,hPost⟩

def rawSymbolMenu (jobs : InputSymbol→AlignedRoutine) : List AlignedRoutine :=
  [jobs .leftEnd,jobs (.bit false),jobs (.bit true),jobs .rightEnd]

def readRawCall (slot : Fin 128) (jobs : InputSymbol→AlignedRoutine) : AlignedRoutine :=
  taggedRoutineSwitch (taggedObservation initZero slot 20) taggedObservationExit
    (rawSymbolMenu jobs) taggedObservationTag

private theorem raw_symbol_exact (jobs : InputSymbol→AlignedRoutine) (obs : InputSymbol) :
    (rawSymbolMenu jobs).get (symbolPC obs)=jobs obs := by
  cases obs with
  | leftEnd => rfl
  | rightEnd => rfl
  | bit f => cases f <;> rfl

theorem read_raw_call_first {N b W : ℕ} (slot : Fin 128) (jobs : InputSymbol→AlignedRoutine)
    (x : Fin N→Bool) (I : Fin (N+2)) (t : ℕ→Symbol) (ws : List (Row 128))
    (hReady : Ready b W t ws) (h0 : bankNumbers ws initZero=0) (hI : bankNumbers ws slot=I.val)
    (post : List (Row 128)→Prop)
    (hJob : ∀ u out, Ready b W u out → Saved ws out → RunBank (jobs (readInput x I)) x 0 b W u post) :
    RunBank (readRawCall slot jobs) x 0 b W t post := by
  obtain ⟨u,out,as,_,hS,hA,hw,hl,hU,hR,hKeep⟩ :=
    tagged_observation_first initZero slot 20 (by decide) x I 0 b t ws h0 hI
      hReady.2.2.1 hReady.1 hReady.rightWidth
  rw [hReady.2.1] at hS hR
  have hSave : Saved ws out := fun j hj => congrArg value (hKeep j (by intro h; rw [h] at hj; omega))
  obtain ⟨v,result,debit,hB,hV,hPost⟩ := hJob u out ⟨hw,hl.trans hReady.2.1,hU,hR⟩ hSave
  have hB' : AlignedRun ((rawSymbolMenu jobs).get (taggedObservationTag
      (taggedObservationPC (C:=128) (readInput x I)))) x 0 (b+1) (b+1+128*W) debit u v := by
    simpa only [tagged_observation_tag,raw_symbol_exact] using hB
  exact ⟨v,result,_,tagged_routine_switch_first _ _ _ _ x 0 (b+1) t u v _ as debit hA hS hB',hV,hPost⟩

def bitMenu (jobs : Bool→AlignedRoutine) : List AlignedRoutine := [jobs false,jobs true]

def readWorkCall (d : Bool) (jobs : Bool→AlignedRoutine) : AlignedRoutine :=
  let Y := replayWordCols d
  (simPrepare d).thenCall (taggedRoutineSwitch (wideBit Y) (wideBitExit Y) (bitMenu jobs)
    (fun pc => finTwoEquiv.symm (bitForWrite Y pc)))

private theorem word_frame (d : Bool) (j : Fin 128) (hj : 44≤j.val) (hW : j≠simWord d) :
    j∉Set.range (replayWordCols d) := by
  rintro ⟨a,rfl⟩
  have he : ∀ r : Fin 8,(replayWordCols d r).val<44 ∨ replayWordCols d r=simWord d := by cases d <;> decide
  rcases he a with h|h
  · omega
  · exact hW h

set_option maxHeartbeats 1450000 in
theorem read_work_call_first {N b W k : ℕ} (d : Bool) (jobs : Bool→AlignedRoutine)
    (x : Fin N→Bool) (i : Fin (N+2)) (t : ℕ→Symbol) (ws : List (Row 128))
    (J : Fin k) (word : Fin (2^k)) (hReady : Ready b W t ws) (hFit : k≤W)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws replayOne=1)
    (hJ : bankNumbers ws (simHead d)=J.val) (hWord : bankNumbers ws (simWord d)=word.val)
    (post : List (Row 128)→Prop)
    (hJob : ∀ u out, Ready b W u out → Saved ws out → RunBank (jobs (word.val.testBit J.val)) x i b W u post) :
    RunBank (readWorkCall d jobs) x i b W t post := by
  obtain ⟨ta,hA,hData,hLeft,hRight⟩ := copy_routine_first initZero (simWordCopies d) x i b t ws
    hReady.2.2.1 hReady.1 hReady.rightWidth
  let a := runCopies (simWordCopies d) ws
  let Y := replayWordCols d
  have hLen : a.length=ws.length := runCopies_length _ _
  have hc (j : Fin 128) : column j a=column (copyOrigin (simWordCopies d) j) ws := runCopies_column _ _ _
  have hn (j : Fin 128) : bankNumbers a j=bankNumbers ws (copyOrigin (simWordCopies d) j) :=
    congrArg value (hc j)
  have hSave : Saved ws a := fun j hj => (hn j).trans (congrArg (bankNumbers ws) (sim_copy_high d j hj))
  have of0 : copyOrigin (simWordCopies d) (Y 0)=initZero := by cases d <;> decide
  have of1 : copyOrigin (simWordCopies d) (Y 1)=simHead d := by cases d <;> decide
  have of2 : copyOrigin (simWordCopies d) (Y 2)=replayOne := by cases d <;> decide
  have of3 : copyOrigin (simWordCopies d) (Y 3)=simWord d := by cases d <;> decide
  have of5 : copyOrigin (simWordCopies d) (Y 5)=initZero := by cases d <;> decide
  have of6 : copyOrigin (simWordCopies d) (Y 6)=replayOne := by cases d <;> decide
  have of7 : copyOrigin (simWordCopies d) (Y 7)=simWord d := by cases d <;> decide
  have val0 : value (column (Y 0) a)=0 := (hn _).trans (of0 ▸ h0)
  have val1 : value (column (Y 1) a)=J.val := (hn _).trans (of1 ▸ hJ)
  have val2 : value (column (Y 2) a)=1 := (hn _).trans (of2 ▸ h1)
  have val5 : value (column (Y 5) a)=0 := (hn _).trans (of5 ▸ h0)
  have val6 : value (column (Y 6) a)=1 := (hn _).trans (of6 ▸ h1)
  have val7 : value (column (Y 7) a)=word.val := (hn _).trans (of7 ▸ hWord)
  have sameW : column (Y 3) a=column (Y 7) a := by rw [hc (Y 3),hc (Y 7),of3,of7]
  have hL := hLen.trans hReady.2.1
  obtain ⟨as,tb,wb,_,hS,hE,hw,hl,_,hStored,hK,hFrame⟩ :=
    wide_bit_first Y x i b ta a J.val val0 val1 val2 val5 val6 sameW
      (J.isLt.trans_le (hL.symm ▸ hFit)) hLeft hData (by rwa [hLen])
  change FirstExit (wideBit Y) x (wideBitExit Y) (wideBitStart Y i b ta) as
    (wideBitEnd Y i b tb ((value (column (Y 7) a)).testBit J.val)) at hE
  let f := word.val.testBit J.val
  let pc : Fin (WideBitSize Y) := rightPC (backPC (Fin.last (Y 5).val) f)
  have hPc : wideBitEnd Y i b tb f=alignedAt pc i (b+1) tb := by
    simp [wideBitEnd,probeBackward,alignedAt,mapConfig,pc,Nat.add_sub_cancel]
  rw [val7,hPc] at hE
  have hTag : bitForWrite Y pc=f := by simp [pc,bitForWrite,rightPC,probeFlag_back]
  have hSaveB : Saved a wb := by
    intro j hj
    by_cases he : j=simWord d
    · subst j
      exact congrArg value hStored
    · exact congrArg value (hK j (word_frame d j hj he))
  have hLB : tb b=marker := (hFrame _ (.inl le_rfl)).trans hLeft
  have hRB : tb (b+1+128*W)=marker := by
    rw [←hL,hFrame _ (.inr (by omega)),hLen,hRight]
  obtain ⟨u,out,debit,hB,hR,hPost⟩ := hJob tb wb ⟨hw,hl.trans hL,hLB,hRB⟩ (hSave.trans hSaveB)
  have hB' : AlignedRun ((bitMenu jobs).get (finTwoEquiv.symm (bitForWrite Y pc)))
        x i (b+1) (b+1+128*W) debit tb u := by
    rw [hTag]
    rw [show (bitMenu jobs).get (finTwoEquiv.symm f)=jobs f by cases f <;> rfl]
    exact hB
  rw [hL] at hS
  have hC := tagged_routine_switch_first (wideBit Y) (wideBitExit Y) (bitMenu jobs)
    (fun p => finTwoEquiv.symm (bitForWrite Y p)) x i (b+1) ta tb u pc as debit hE hS hB'
  rw [hReady.2.1] at hA
  exact ⟨u,out,_,hA.then hC,hR,hPost⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
