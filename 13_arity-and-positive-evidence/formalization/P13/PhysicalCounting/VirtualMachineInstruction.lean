import P13.PhysicalCounting.VirtualMachineStep

/-! Execute one selected bounded instruction of either simulated
machine, including acceptance, rejection and head overruns. The
output/observation dispatch is intentionally separate. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

abbrev SimState (q ni k : ℕ) :=
  Option (Option (Fin q × Fin ni × Fin k × Fin (2^k)))

def simApply {q ni k : ℕ} (inst : Instruction q) (I : Fin ni) (J : Fin k)
    (word : Fin (2^k)) : SimState q ni k :=
  match inst with
  | .accept => none
  | .reject => some none
  | .next s v di dj =>
    match move di I,move dj J with
    | some a,some b => some (some (s,a,b,packedWrite word J v))
    | _,_ => some none

def StateBank {q ni k : ℕ} (d : Bool) (ws : List (Row 128)) : SimState q ni k → Prop
  | none => bankNumbers ws (simStatus d)=1
  | some none => bankNumbers ws (simStatus d)=2
  | some (some (s,I,J,w)) => bankNumbers ws (simStatus d)=0 ∧ LiveBank d ws s I J w

def StableFrame (d : Bool) (ws out : List (Row 128)) : Prop :=
  ∀ j : Fin 128, 44≤j.val → j≠simPC d → j≠simInput d → j≠simHead d →
    j≠simWord d → j≠simStatus d → bankNumbers out j=bankNumbers ws j

private theorem sim_slots_ne (d : Bool) {i j : Fin 7} (h : i≠j) : simSlot d i≠simSlot d j := by
  intro he
  apply h
  apply Fin.ext
  cases d <;> have hv := congrArg Fin.val he <;> simp [simSlot] at hv <;> exact hv

def recordMove (d : Bool) (v : Bool) (di dj : Direction) : AlignedRoutine :=
  let R := wideRecordedNext d v di dj
  let prep := simPrepare d
  ⟨prep.control+_, link prep.code R prep.stop (fun _ => R.initial),secondExit (wideNextActionExit (replayWordCols d))⟩

def recordMoveGood (d : Bool) (v : Bool) (di dj : Direction) :
    Fin (recordMove d v di dj).control→Bool :=
  secondExit (wideNextActionGood (replayWordCols d))

def simNextMenu (d : Bool) (p : ℕ) : List AlignedRoutine :=
  [loadConstant (simStatus d) 2,loadConstant (simPC d) p]

def simNext (d : Bool) (p : ℕ) (v : Bool) (di dj : Direction) : AlignedRoutine :=
  let R := recordMove d v di dj
  taggedRoutineSwitch R.code R.stop (simNextMenu d p)
    (fun pc => finTwoEquiv.symm (recordMoveGood d v di dj pc))

def simExecute {q : ℕ} (d : Bool) (inst : Instruction q) : AlignedRoutine :=
  match inst with
  | .accept => loadConstant (simStatus d) 1
  | .reject => loadConstant (simStatus d) 2
  | .next s v di dj => simNext d s.val v di dj

private theorem next_menu (d : Bool) (p : ℕ) (ok : Bool) :
    (simNextMenu d p).get (finTwoEquiv.symm ok)= if ok then loadConstant (simPC d) p
      else loadConstant (simStatus d) 2 := by cases ok <;> rfl

private theorem move_tag_good {ni k : ℕ} (d v : Bool) (di dj : Direction) (I : Fin ni) (J : Fin k) :
    recordMoveGood d v di dj (rightPC (nextReturnPC d di dj I J)) =
      ((move di I).isSome && (move dj J).isSome) := by
  change secondExit (wideNextActionGood (replayWordCols d))
    (rightPC (q:=(simPrepare d).control) (nextReturnPC d di dj I J))=_
  rw [show secondExit (wideNextActionGood (replayWordCols d))
    (rightPC (q:=(simPrepare d).control) (nextReturnPC d di dj I J))=
    wideNextActionGood (replayWordCols d) (nextReturnPC d di dj I J) by
      simp [secondExit,rightPC]]
  exact next_return_good d di dj I J

set_option maxHeartbeats 1900000 in
theorem sim_execute_first {N q ni k : ℕ} (d : Bool) (inst : Instruction q)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (s : Fin q) (I : Fin ni) (J : Fin k) (word : Fin (2^k))
    (hBank : LiveBank d ws s I J word) (hLive : bankNumbers ws (simStatus d)=0)
    (hFit : k≤ws.length) (hSize : max q 3≤2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit, AlignedRun (simExecute d inst) x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      StateBank d out (simApply inst I J word) ∧ StableFrame d ws out := by
  have hDst : initZero≠simStatus d := by cases d <;> decide
  have hPC : initZero≠simPC d := by cases d <;> decide
  have hMax : 2<2^ws.length := (by decide : 2<3).trans_le ((le_max_right _ _).trans hSize)
  have terminal (tag : ℕ) (ht : tag≤2) :
      ∃ u out debit, AlignedRun (loadConstant (simStatus d) tag) x i (b+1) (b+1+128*ws.length) debit t u ∧
        Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
        bankNumbers out (simStatus d)=tag ∧ StableFrame d ws out := by
    obtain ⟨u,out,d',hA,hw,hl,hL',hR',hF⟩ :=
      load_constant_first (simStatus d) tag x i b t ws hDst hBank.zero (ht.trans_lt hMax) hL hRows hR
    refine ⟨u,out,d',hA,hw,hl,hL',hR',by rw [hF,Function.update_self],?_⟩
    intro j _ _ _ _ _ hs
    rw [hF,Function.update_of_ne hs]
  cases inst with
  | accept => exact terminal 1 (by decide)
  | reject => exact terminal 2 (by decide)
  | next p v di dj =>
    obtain ⟨ta,a,as,hAS,hAE,hData,hLen,hLeft,hRight,hN⟩ :=
      wide_recorded_next_first d v di dj x i b t ws s I J word hBank hFit hL hRows hR
    let R := recordMove d v di dj
    let ret : Fin R.control := rightPC (nextReturnPC d di dj I J)
    let tag := (move di I).isSome && (move dj J).isSome
    have htag : recordMoveGood d v di dj ret=tag := move_tag_good _ _ _ _ _ _
    have hA : FirstExit R.code x R.stop (alignedAt R.code.initial i (b+1) t) as (alignedAt ret i (b+1) ta) := hAE
    have hS : BoundedTrace R.code x (b+1+128*ws.length) (alignedAt R.code.initial i (b+1) t) as := hAS
    have hz : bankNumbers a initZero=0 :=
      (hN.preserved _ (by decide) (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)).trans hBank.zero
    have hCap : tag = true → p.val<2^a.length := fun _ =>
      hLen.symm ▸ p.isLt.trans_le ((le_max_left _ _).trans hSize)
    have hCap' : 2<2^a.length := hLen.symm ▸ hMax
    let col := if tag then simPC d else simStatus d
    let val := if tag then p.val else 2
    have hCol : initZero≠col := by cases he : tag <;> simp [col,he,hPC,hDst]
    have hVal : val<2^a.length := by cases he : tag <;> simp [val,he,hCap,hCap']
    obtain ⟨u,out,debit,hB,hw,hl,hL',hR',hOut⟩ :=
      load_constant_first col val x i b ta a hCol hz hVal hLeft hData (by rwa [hLen])
    rw [hLen] at hB hR'
    have hDown : AlignedRun ((simNextMenu d p.val).get (finTwoEquiv.symm (recordMoveGood d v di dj ret)))
        x i (b+1) (b+1+128*ws.length) debit ta u := by
      rw [htag,next_menu]
      cases he : tag <;> simpa [col,val,he] using hB
    refine ⟨u,out,_,tagged_routine_switch_first R.code R.stop (simNextMenu d p.val)
      (fun pc => finTwoEquiv.symm (recordMoveGood d v di dj pc)) x i (b+1) t ta u ret as debit hA hS hDown,
      hw,hl.trans hLen,hL',hR',?_,?_⟩
    · have hFailed (he : tag=false) : bankNumbers out (simStatus d)=2 := by
        rw [hOut,show col=simStatus d by simp [col,he],Function.update_self]
        simp [val,he]
      cases hI : move di I with
      | none => simpa only [simApply,hI,StateBank] using hFailed (by simp [tag,hI])
      | some I' =>
        cases hJ : move dj J with
        | none => simpa only [simApply,hI,hJ,StateBank] using hFailed (by simp [tag,hI,hJ])
        | some J' =>
          have hTrue : tag=true := by simp [tag,hI,hJ]
          have hC : col=simPC d := by simp [col,hTrue]
          have changeOnly (j : Fin 128) (hj : j≠simPC d) : bankNumbers out j=bankNumbers a j := by
            rw [hOut,hC,Function.update_of_ne hj]
          have keep (j : Fin 7) (h1 : j≠0) (h2 : j≠1) (h3 : j≠2) (h4 : j≠3) :
              bankNumbers out (simSlot d j)=bankNumbers ws (simSlot d j) :=
            (changeOnly _ (sim_slots_ne d h1)).trans
              (hN.preserved _ (sim_data_high d j) (sim_slots_ne d h4) (sim_slots_ne d h2) (sim_slots_ne d h3))
          have keepConst (j : Fin 128) (hj : 44≤j.val) (h1 : j≠simPC d)
              (h2 : j≠simInput d) (h3 : j≠simHead d) (h4 : j≠simWord d) :
              bankNumbers out j=bankNumbers ws j :=
            (changeOnly _ h1).trans (hN.preserved _ hj h4 h2 h3)
          obtain ⟨hpos,hwork⟩ := hN.positions I' J' hI hJ
          have hstate : bankNumbers out (simPC d)=p.val := by rw [hOut,hC,Function.update_self]; simp [val,hTrue]
          simpa only [simApply,hI,hJ,StateBank] using And.intro
            ((keep 6 (by decide) (by decide) (by decide) (by decide)).trans hLive)
            (show LiveBank d out p I' J' (packedWrite word J v) from
              ⟨(keepConst _ (by decide) (by cases d <;> decide) (by cases d <;> decide)
                (by cases d <;> decide) (by cases d <;> decide)).trans hBank.zero,
                (keepConst _ (by decide) (by cases d <;> decide) (by cases d <;> decide)
                (by cases d <;> decide) (by cases d <;> decide)).trans hBank.one,
                hstate,(changeOnly _ (sim_slots_ne d (by decide : (1 : Fin 7)≠0))).trans hpos,
                (changeOnly _ (sim_slots_ne d (by decide : (2 : Fin 7)≠0))).trans hwork,
                (changeOnly _ (sim_slots_ne d (by decide : (3 : Fin 7)≠0))).trans hN.written,
                (keep 4 (by decide) (by decide) (by decide) (by decide)).trans hBank.inputLimit,
                (keep 5 (by decide) (by decide) (by decide) (by decide)).trans hBank.workLimit⟩)
    · intro j hj hp hi hJ hw hs
      have hc : j≠col := by cases he : tag <;> simp [col,he,hp,hs]
      rw [hOut,Function.update_of_ne hc,hN.preserved _ hj hw hi hJ]

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
