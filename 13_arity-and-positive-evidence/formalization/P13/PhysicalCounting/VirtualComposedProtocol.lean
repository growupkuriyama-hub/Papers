import P13.PhysicalCounting.VirtualController
import P13.PhysicalCounting.VirtualScheduleModel

/-! Tape refinement of each of the three scheduler states.
All conditions concern the original writer and the two live
recorded banks. No virtual-input oracle is a theorem premise. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput TwoTrack.CommandLoop

def schedulePlace {q c n k : ℕ} : Schedule c q n k→Phase c
  | .choose _ => choosePhase
  | .packet a _ => packetPhase a
  | .status _ => statusPhase

def scheduleStored {q c n k : ℕ} : Schedule c q n k→Packed q n k
  | .choose s => some (some s)
  | .packet _ s => some (some s)
  | .status p => p

def ScheduleBank {p q c N n k : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (b W u : ℕ) (m : Phase c) (cfg : Config (composedWidth A B) N) (r : Schedule c q n k) : Prop :=
  ∃ t ws, m=schedulePlace r ∧ cfg=readyAt A B m b t ∧ Ready b W t ws ∧
    FeederFields N u ws ∧ StateBank true ws (scheduleStored r)

theorem StateBank.saved {q ni k : ℕ} {d : Bool} {a b : List (Row 128)} {r : SimState q ni k}
    (h : StateBank d a r) (hSave : Saved a b) : StateBank d b r := by
  have hS := hSave (simStatus d) (sim_data_high d 6)
  rcases r with _|(_|⟨s,I,J,w⟩)
  · exact hS.trans h
  · exact hS.trans h
  · exact ⟨hS.trans h.1,h.2.saved hSave⟩

private theorem choose_reports {p q c N b W : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (x : Fin N→Bool) (t : ℕ→Symbol) : Reports A B choosePhase x b W t t 0 := by
  apply lift_local_report
  rw [composed_block_choose]
  refine ⟨⟨0,by change 0<1; decide⟩,[],.done rfl,.nil ?_,rfl⟩
  change b+1≤b+1+128*W
  omega

@[simp] theorem phase_route_choose {c : ℕ} (a : Fin c) :
    routeChoice (choosePhase (c:=c)) 0 a=.next (packetPhase a) .stay .stay := by
  simp [routeChoice,leftPC]

@[simp] theorem phase_route_packet {c : ℕ} (a b : Fin c) (f : Fin 4) :
    routeChoice (packetPhase a) f b=.next statusPhase .stay .stay := by simp [routeChoice,rightPC]

private theorem phase_route_status {c : ℕ} (a : Fin c) (f : Fin 3) :
    routeChoice (statusPhase (c:=c)) f.castSucc a=
      if f=0 then .next choosePhase .stay .stay else if f=1 then .accept else .reject := by
  fin_cases f <;> rfl

private theorem packet_tag_emit {c : ℕ} (a : Fin c) (e : Option Bool) :
    controllerEmit (packetPhase a) (emissionTag e).castSucc=e := by
  cases e with
  | none => simp [controllerEmit,rightPC,emissionTag]
  | some f => cases f <;> simp [controllerEmit,rightPC,emissionTag]

private theorem fin_status_value {q n k : ℕ} (d : Bool) (ws : List (Row 128)) (r : Packed q n k)
    (h : StateBank d ws r) : bankNumbers ws (simStatus d)=(statusOf r).val := by
  rcases r with _|(_|_)
  · exact h
  · exact h
  · exact h.1

set_option maxHeartbeats 2000000 in
theorem composed_protocol {p q c N b W slope shift k : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (default : Fin c) (x : Fin N→Bool) (out : List Bool)
    (hFitUp : slope*inputBits N+shift+1≤W) (hFitDown : k+1≤W)
    (hCapacity : replayWidth p slope shift N≤W) (hSize : max p 4≤2^W) (hSizeDown : max q 3≤2^W)
    (hSpace : ∀ as, Within A.machine x (slope*inputBits N+shift) (unboundedStart A.machine) as)
    (report : List (Fin 1))
    (hTotal : read (unboundedStep A.machine x) (unboundedStart A.machine) report=none)
    (hOutput : emission (unboundedStep A.machine x) (A.outputAt x) (unboundedStart A.machine) report=out) :
    Protocol (composedDriver A B) x (b+1+128*W)
      (scheduleNext (k:=k) B (listInput out)) (scheduleEmit B (listInput out)) controllerEmit
      (ScheduleBank A B b W (slope*inputBits N+shift)) := by
  refine ⟨(fun m s a d => driver_cmd_blind A B m x s a d),?_⟩
  intro m cfg r hBank
  obtain ⟨t,ws,hm,hCfg,hReady,hMeta,hState⟩ := hBank
  subst m
  subst cfg
  cases r with
  | choose live =>
    obtain ⟨pc,as,hExit,hBounds,hRet⟩ := choose_reports A B x t (b:=b) (W:=W)
    refine ⟨pc,0,b+1,t,0,as,hExit,hBounds,hRet,?_⟩
    intro a
    refine ⟨by simp [scheduleEmit,schedulePlace,controllerEmit,leftPC],?_⟩
    change RefinesReturn _ _ (resume (composedDriver A B) x choosePhase (alignedAt pc 0 (b+1) t) a)
    rw [report_resume A B choosePhase pc x 0 a b t hRet]
    change RefinesReturn _ (some (some (Schedule.packet a live))) (reportedResult A B choosePhase 0 a b t)
    simp only [reportedResult,phase_route_choose,RefinesReturn]
    exact ⟨t,ws,rfl,rfl,hReady,hMeta,hState⟩
  | packet chosen live =>
    rcases live with ⟨s,I,J,w⟩
    let cur : Packed q out.length k := some (some (s,I,J,w))
    let nxt := packedStep B.machine (listInput out) cur chosen
    let emitted := downEmission B (listInput out) cur chosen
    let result := emissionTag emitted
    have hSafe : LiveBank true ws s I J w := hState.2
    obtain ⟨u,res,debit,hA,hR,hP⟩ :=
      down_packet_first A B chosen x out s I J w t ws hReady hMeta hSafe hState.1 hFitUp hFitDown
        hCapacity hSize hSizeDown hSpace report hTotal hOutput
    have hA' : RunBank (downPacket A B chosen) x 0 b W t
        (fun res => bankNumbers res initZero=0 ∧ bankNumbers res composedEmitCell=result.val ∧
          (StateBank true res nxt ∧ FeederFields N (slope*inputBits N+shift) res)) :=
      ⟨u,res,debit,hA,hR,hP.2.2.zero,hP.2.1,hP.1,hP.2.2⟩
    obtain ⟨v,bank,hF,hFresh,old,hOld,hSaved⟩ :=
      report_tag_keep default _ composedEmitCell x t result _ hA'
    have hPart : LocalReport (composedBlock A B (packetPhase chosen)) x b W t v result.castSucc := by
      rwa [composed_block_packet]
    obtain ⟨pc,as,hExit,hBounds,hRet⟩ := lift_local_report A B (packetPhase chosen) x t v result.castSucc hPart
    refine ⟨pc,0,b+1,v,result.castSucc,as,hExit,hBounds,hRet,?_⟩
    intro a
    refine ⟨(packet_tag_emit chosen emitted).symm,?_⟩
    change RefinesReturn _ _ (resume (composedDriver A B) x (packetPhase chosen) (alignedAt pc 0 (b+1) v) a)
    rw [report_resume A B (packetPhase chosen) pc x _ a b v hRet]
    change RefinesReturn _ (some (some (Schedule.status (c:=c) nxt))) (reportedResult A B (packetPhase chosen) result.castSucc a b v)
    simp only [reportedResult,phase_route_packet,RefinesReturn]
    exact ⟨v,bank,rfl,rfl,hFresh,hOld.2.saved hSaved,hOld.1.saved hSaved⟩
  | status stored =>
    let result := statusOf stored
    let P : List (Row 128)→Prop :=
      fun bank => FeederFields N (slope*inputBits N+shift) bank ∧ StateBank true bank stored
    have hReady' : RunBank AlignedRoutine.skip x 0 b W t
        (fun bank => bankNumbers bank initZero=0 ∧ bankNumbers bank (simStatus true)=result.val ∧ P bank) :=
      ⟨t,ws,0,aligned_skip _ _ _ _ (by omega) _,hReady,hMeta.zero,fin_status_value true _ stored hState,hMeta,hState⟩
    obtain ⟨u,bank,hF,hR,old,hOld,hSaved⟩ :=
      report_tag_keep default .skip (simStatus true) x t result P hReady'
    have hPart : LocalReport (composedBlock A B statusPhase) x b W t u result.castSucc := by
      rwa [composed_block_status]
    obtain ⟨pc,as,hExit,hBounds,hRet⟩ := lift_local_report A B statusPhase x t u result.castSucc hPart
    refine ⟨pc,0,b+1,u,result.castSucc,as,hExit,hBounds,hRet,?_⟩
    intro a
    refine ⟨by simp [scheduleEmit,schedulePlace,controllerEmit,leftPC],?_⟩
    change RefinesReturn _ _ (resume (composedDriver A B) x statusPhase (alignedAt pc 0 (b+1) u) a)
    rw [report_resume A B statusPhase pc x _ a b u hRet]
    simp only [reportedResult,phase_route_status]
    rcases stored with _|(_|s)
    · trivial
    · trivial
    · exact ⟨u,bank,rfl,rfl,hR,hOld.1.saved hSaved,hOld.2.saved hSaved⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
