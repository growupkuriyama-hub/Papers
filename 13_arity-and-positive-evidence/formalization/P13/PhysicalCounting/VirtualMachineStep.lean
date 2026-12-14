import P13.PhysicalCounting.WideNextAction
import P13.PhysicalCounting.VirtualCursorRead
import P13.PhysicalCounting.FiniteRoutineSwitch

/-! A shared work area for the two simulated machines. Their saved
register ranges are disjoint. The actual arithmetic scratch is
reused, but the other machine, the replay cursor and the constant
columns survive every attempted move. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def simSlot (downstream : Bool) (j : Fin 7) : Fin 128 :=
  ⟨(if downstream then 68 else 60)+j.val,by have h := j.isLt; cases downstream <;> simp <;> omega⟩

abbrev replayOne : Fin 128 := 45
abbrev simPC (d : Bool) := simSlot d 0
abbrev simInput (d : Bool) := simSlot d 1
abbrev simHead (d : Bool) := simSlot d 2
abbrev simWord (d : Bool) := simSlot d 3
abbrev simInputBound (d : Bool) := simSlot d 4
abbrev simWorkBound (d : Bool) := simSlot d 5
abbrev simStatus (d : Bool) := simSlot d 6

def replayWordCols (d : Bool) : Fin 8↪Fin 128 :=
  ⟨![2,3,4,5,6,7,8,simWord d],by cases d <;> decide⟩

def replayHeadCols (d : Bool) : Fin 6↪Fin 128 :=
  ⟨![10,simInput d,simInputBound d,simHead d,simWorkBound d,15],by cases d <;> decide⟩

theorem replay_slots_disjoint : Disjoint (Set.range (simSlot true)) (Set.range (simSlot false)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨j,rfl⟩ ⟨k,he⟩
  exact (by decide : ∀ j k,simSlot true j≠simSlot false k) j k he.symm

private theorem replay_word_head_disjoint (d : Bool) :
    Disjoint (Set.range (replayWordCols d)) (Set.range (replayHeadCols d)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨j,rfl⟩ ⟨k,h⟩
  exact (by cases d <;> decide : ∀ j k,replayWordCols d j≠replayHeadCols d k) j k h.symm

def simWordCopies (d : Bool) : List (Fin 128×Fin 128) :=
  [(initZero,2),(simHead d,3),(replayOne,4),(simWord d,5),(initZero,7),(replayOne,8),(replayOne,10)]

def simPrepare (d : Bool) : AlignedRoutine := copyRoutine initZero (simWordCopies d)

theorem sim_copy_high (d : Bool) (j : Fin 128) (hj : 44≤j.val) :
    copyOrigin (simWordCopies d) j=j := by
  have hn (k : Fin 128) (hk : k.val<44) : j≠k := by intro he; rw [he] at hj; omega
  simp [simWordCopies,copyOrigin,hn _ (by decide : (2 : Fin 128).val<44),
    hn _ (by decide : (3 : Fin 128).val<44),hn _ (by decide : (4 : Fin 128).val<44),
    hn _ (by decide : (5 : Fin 128).val<44),hn _ (by decide : (7 : Fin 128).val<44),
    hn _ (by decide : (8 : Fin 128).val<44),hn _ (by decide : (10 : Fin 128).val<44)]

theorem sim_data_high (d : Bool) (j : Fin 7) : 44≤(simSlot d j).val := by
  cases d <;> exact (by decide : ∀ j : Fin 7,44≤(simSlot _ j).val) j

structure LiveBank {q ni k : ℕ} (d : Bool) (ws : List (Row 128))
    (s : Fin q) (I : Fin ni) (J : Fin k) (word : Fin (2^k)) : Prop where
  zero : bankNumbers ws initZero=0
  one : bankNumbers ws replayOne=1
  control : bankNumbers ws (simPC d)=s.val
  position : bankNumbers ws (simInput d)=I.val
  workHead : bankNumbers ws (simHead d)=J.val
  workWord : bankNumbers ws (simWord d)=word.val
  inputLimit : bankNumbers ws (simInputBound d)=ni
  workLimit : bankNumbers ws (simWorkBound d)=k

def wideRecordedNext (d : Bool) (v : Bool) (di dj : Direction) : Source (WideNextActionSize (replayWordCols d)) 1 :=
  wideNextAction (replayWordCols d) (replayHeadCols d) v di dj

structure NextBank {ni k : ℕ} (d : Bool) (v : Bool) (di dj : Direction)
    (I : Fin ni) (J : Fin k) (word : Fin (2^k)) (ws out : List (Row 128)) : Prop where
  written : bankNumbers out (simWord d)=(packedWrite word J v).val
  positions : ∀ a b,move di I=some a → move dj J=some b →
    bankNumbers out (simInput d)=a.val ∧ bankNumbers out (simHead d)=b.val
  preserved : ∀ p : Fin 128,44≤p.val → p≠simWord d → p≠simInput d → p≠simHead d →
    bankNumbers out p=bankNumbers ws p

private theorem high_outside_word (d : Bool) (j : Fin 128) (hj : 44≤j.val) (hW : j≠simWord d) :
    j∉Set.range (replayWordCols d) := by
  rintro ⟨a,rfl⟩
  have he : ∀ r : Fin 8,(replayWordCols d r).val<44 ∨ replayWordCols d r=simWord d := by cases d <;> decide
  rcases he a with h|h
  · omega
  · exact hW h

private def outPC {q N : ℕ} (fallback : Fin q) (u : Config q N) : Fin q :=
  match u with
  | some (some (p,_,_,_)) => p
  | _ => fallback

def nextReturnPC {ni k : ℕ} (d : Bool) (di dj : Direction)
    (I : Fin ni) (J : Fin k) : Fin (WideNextActionSize (replayWordCols d)) :=
  let A := wideRecordedNext d false di dj
  outPC A.initial (mapConfig rightPC
    (wideHeadOutcome (replayHeadCols d) di dj (0 : Fin 2) 0 (fun _ => blank) I J))

private theorem next_outcome_pc {N ni k : ℕ} (d : Bool) (di dj : Direction)
    (I : Fin ni) (J : Fin k) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) :
    mapConfig (@rightPC (wideWorkPatch (replayWordCols d) false).control (WideHeadWidth 128))
      (wideHeadOutcome (replayHeadCols d) di dj i b t I J) =
      alignedAt (nextReturnPC d di dj I J) i (b+1) t := by
  cases he : move di I <;> simp only [nextReturnPC,wideHeadOutcome,he] <;> rfl

theorem next_return_good {ni k : ℕ} (d : Bool) (di dj : Direction) (I : Fin ni) (J : Fin k) :
    wideNextActionGood (replayWordCols d) (nextReturnPC d di dj I J) =
      ((move di I).isSome && (move dj J).isSome) := by
  have h := wide_next_action_good (replayWordCols d) (replayHeadCols d) di dj
    (0 : Fin 2) 0 (fun _ => blank) I J
  rw [next_outcome_pc] at h
  exact h

set_option maxHeartbeats 1400000 in
theorem wide_recorded_next_first {N q ni k : ℕ} (d : Bool) (v : Bool) (di dj : Direction)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s : Fin q) (I : Fin ni) (J : Fin k) (word : Fin (2^k)) (hBank : LiveBank d ws s I J word)
    (hFit : k≤ws.length) (hL : t b=marker) (hRows : Rows t (b+1) ws)
    (hR : t (b+1+128*ws.length)=marker) :
    let A := wideRecordedNext d v di dj
    let start := alignedAt (simPrepare d).code.initial i (b+1) t
    let stop := wideNextActionExit (replayWordCols d)
    let code := link (simPrepare d).code A (simPrepare d).stop (fun _ => A.initial)
    ∃ u out as, BoundedTrace code x (b+1+128*ws.length) (mapConfig leftPC start) as ∧
      FirstExit code x (secondExit stop) (mapConfig leftPC start) as
        (alignedAt (rightPC (nextReturnPC d di dj I J)) i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      NextBank d v di dj I J word ws out := by
  obtain ⟨ta,hPrep,hData,hLeft,hRight⟩ := copy_routine_first initZero (simWordCopies d) x i b t ws hL hRows hR
  let a := runCopies (simWordCopies d) ws
  let W := replayWordCols d
  let H := replayHeadCols d
  have hLen : a.length=ws.length := runCopies_length _ _
  have hc (j : Fin 128) : column j a=column (copyOrigin (simWordCopies d) j) ws := runCopies_column _ _ _
  have hn (j : Fin 128) : bankNumbers a j=bankNumbers ws (copyOrigin (simWordCopies d) j) :=
    congrArg value (hc j)
  have keep (j : Fin 128) (hj : 44≤j.val) : bankNumbers a j=bankNumbers ws j := by rw [hn,sim_copy_high _ _ hj]
  have of0 : copyOrigin (simWordCopies d) (W 0)=initZero := by cases d <;> decide
  have of1 : copyOrigin (simWordCopies d) (W 1)=simHead d := by cases d <;> decide
  have of2 : copyOrigin (simWordCopies d) (W 2)=replayOne := by cases d <;> decide
  have of3 : copyOrigin (simWordCopies d) (W 3)=simWord d := by cases d <;> decide
  have of5 : copyOrigin (simWordCopies d) (W 5)=initZero := by cases d <;> decide
  have of6 : copyOrigin (simWordCopies d) (W 6)=replayOne := by cases d <;> decide
  have of7 : copyOrigin (simWordCopies d) (W 7)=simWord d := by cases d <;> decide
  have ofH : copyOrigin (simWordCopies d) (H 0)=replayOne := by cases d <;> decide
  have val0 : value (column (W 0) a)=0 := (hn _).trans (of0 ▸ hBank.zero)
  have val1 : value (column (W 1) a)=J.val := (hn _).trans (of1 ▸ hBank.workHead)
  have val2 : value (column (W 2) a)=1 := (hn _).trans (of2 ▸ hBank.one)
  have val5 : value (column (W 5) a)=0 := (hn _).trans (of5 ▸ hBank.zero)
  have val6 : value (column (W 6) a)=1 := (hn _).trans (of6 ▸ hBank.one)
  have val7 : value (column (W 7) a)=word.val := (hn _).trans (of7 ▸ hBank.workWord)
  have hh0 : value (column (H 0) a)=1 := (hn _).trans (ofH ▸ hBank.one)
  have sameW : column (W 3) a=column (W 7) a := by rw [hc (W 3),hc (W 7),of3,of7]
  have hh1 : value (column (H 1) a)=I.val := (keep _ (sim_data_high d 1)).trans hBank.position
  have hh2 : value (column (H 2) a)=ni := (keep _ (sim_data_high d 4)).trans hBank.inputLimit
  have hh3 : value (column (H 3) a)=J.val := (keep _ (sim_data_high d 2)).trans hBank.workHead
  have hh4 : value (column (H 4) a)=k := (keep _ (sim_data_high d 5)).trans hBank.workLimit
  obtain ⟨u,out,bs,hBS,hBE,hOut,hLenB,hLeftB,hRightB,hN⟩ :=
    wide_next_action_first W H (replay_word_head_disjoint d) v di dj x i b ta a I J J word
      val0 val1 val2 val5 val6 sameW val7 (hLen.symm ▸ hFit) hh0 hh1 hh2 hh3 hh4
      hLeft hData (by rwa [hLen])
  rw [hLen] at hBS hRightB
  rw [next_outcome_pc] at hBE
  obtain ⟨p,as,_,hAS,hAE⟩ := hPrep.trace
  let A := wideRecordedNext d v di dj
  have hResume : resumeConfig (fun (_ : Fin (simPrepare d).control) => A.initial) (alignedAt p i (b+1) ta)=
      alignedAt A.initial i (b+1) ta := rfl
  have hExit := linked_first_exit (simPrepare d).code A (simPrepare d).stop (wideNextActionExit W)
    (fun _ => A.initial) x (0 : Fin 1) hAE (hResume.symm ▸ hBE)
  obtain ⟨hBound,_⟩ := hAE.chain_bounded (simPrepare d).code A (simPrepare d).stop
    (fun _ => A.initial) x (0 : Fin 1) hAS (hResume.symm ▸ hBS)
  refine ⟨u,out,as++0::bs,hBound,hExit,hOut,hLenB.trans hLen,hLeftB,hRightB,⟨hN.outputWord,?_,?_⟩⟩
  · intro i' j' hI hJ
    have hWork := hN.workHead
    rw [hI] at hWork
    exact ⟨hN.inputHead i' hI,hWork j' hJ⟩
  · intro j hj hW hI hJ
    have h15 : j≠H 5 := by intro he; rw [he] at hj; change 44≤15 at hj; omega
    exact (congrArg value (hN.frame j (high_outside_word d j hj hW) hI hJ h15)).trans (keep j hj)

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
