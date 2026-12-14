import P13.PhysicalCounting.DiagnosticWidthGuardedTest
import P13.PhysicalCounting.DiagnosticFooterValidation
import P13.PhysicalBankEmbedding

/-! One physical pass over a fixed-width payload: the input head is
never reset between cells. The bank counts down the number of cells,
while a separate local counter consumes exactly one cell's bits. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def CellsFrom {N : ℕ} (x : Fin N→Bool) (n w start count : ℕ) : Prop :=
  ∀ k,k<count → inputBlock x ((start+k)*w) w<n

theorem cells_from_succ {N : ℕ} (x : Fin N→Bool) (n w start count : ℕ) :
    CellsFrom x n w start (count+1) ↔
      inputBlock x (start*w) w<n ∧ CellsFrom x n w (start+1) count := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega),?_⟩
    intro k hk
    have he : start+1+k=start+(k+1) := by omega
    rw [he]
    exact h (k+1) (by omega)
  · rintro ⟨h,h'⟩ k hk
    cases k with
    | zero => simpa using h
    | succ k =>
      have he : start+(k+1)=start+1+k := by omega
      rw [he]
      exact h' k (by omega)

theorem footer_cells_from_iff (F : TableFooter) (hm : 0<F.alphabet) :
    FooterCellsInRange F ↔ CellsFrom (footerInput F) F.states F.bits 0 (F.states*F.alphabet) := by
  constructor
  · intro h k hk
    have hp : k/F.alphabet<F.states := (Nat.div_lt_iff_lt_mul hm).mpr hk
    have ha := Nat.mod_lt k hm
    have he : (k/F.alphabet)*F.alphabet+k%F.alphabet=k := by
      rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    have hCell := h ⟨k/F.alphabet,hp⟩ ⟨k%F.alphabet,ha⟩
    change inputBlock (footerInput F) (((k/F.alphabet)*F.alphabet+k%F.alphabet)*F.bits) F.bits<F.states at hCell
    rw [he] at hCell
    simpa only [Nat.zero_add] using hCell
  · intro h p a
    have hB : p.val*F.alphabet+a.val<F.states*F.alphabet := calc
      _ < p.val*F.alphabet+F.alphabet := Nat.add_lt_add_left a.isLt _
      _ = (p.val+1)*F.alphabet := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt p.isLt)
    simpa only [CellsFrom,Nat.zero_add] using h (p.val*F.alphabet+a.val) hB

structure SweepLayout (C : ℕ) where
  block : Fin 4↪Fin C
  remaining : Fin C
  states : Fin C
  width : Fin C
  remainingOut : remaining∉Set.range block
  statesOut : states∉Set.range block
  widthOut : width∉Set.range block
  statesRemain : states≠remaining
  widthRemain : width≠remaining

private theorem away {C : ℕ} {L : SweepLayout C} {k : Fin C} (h : k∉Set.range L.block) (j : Fin 4) :
    k≠L.block j := fun he => h ⟨j,he.symm⟩

def scanSlot (p : Fin 4) : Fin 11 := ⟨5+p.val,by omega⟩

private def scanLocal (p : Fin 11) (h : 5≤p.val ∧ p.val<8) : Fin 4 :=
  ⟨p.val-5,by omega⟩

private def liftScanJump : Wide.Jump 4 → Wide.Jump 11
  | .next k d => .next (scanSlot k) d
  | .accept => .accept
  | .reject => .reject

def sweepDriver {C : ℕ} (L : SweepLayout C) : Driver C 11 1 where
  entry := 0
  cmd p :=
    if h : 5≤p.val ∧ p.val<8 then (liftDriver L.block blockDriver).cmd (scanLocal p h)
    else if p=0 then decreaseCommand (L.block 0) L.remaining
    else if p=1 then ⟨.copy,L.width,L.block 1,false⟩
    else if p=2 then ⟨.copy,L.block 0,L.block 2,false⟩
    else if p=3 then increaseCommand (L.block 0) (L.block 2)
    else if p=4 then ⟨.copy,L.block 0,L.block 3,false⟩
    else ⟨.subtract,L.states,L.block 3,false⟩
  branch p f x c :=
    if h : 5≤p.val ∧ p.val<8 then liftScanJump ((liftDriver L.block blockDriver).branch (scanLocal p h) f x c)
    else if p=0 then .next (if f then 9 else 1) .stay
    else if p=1 then .next 2 .stay
    else if p=2 then .next 3 .stay
    else if p=3 then .next 4 .stay
    else if p=4 then .next 5 .stay
    else .next (if f then 0 else 10) .stay

def sweepStop (p : Fin 11) : Bool := decide (9≤p.val)
def sweepResult (good : Bool) : Fin 11 := if good then 9 else 10

private def scanSnapshot {C N : ℕ} (s : Snapshot C 4 N) : Snapshot C 11 N :=
  ⟨scanSlot s.pc,s.inputHead,s.rows⟩

private theorem scan_next {C N : ℕ} (L : SweepLayout C) (x : Fin N→Bool)
    (s t : Snapshot C 4 N) (a : Fin 1) (hp : blockDone s.pc=false)
    (h : nextLive (liftDriver L.block blockDriver) x s a=some t) :
    nextLive (sweepDriver L) x (scanSnapshot s) a=some (scanSnapshot t) := by
  have hp3 : s.pc.val<3 := by
    have hne : s.pc≠3 := by simpa only [blockDone,decide_eq_false_iff_not] using hp
    have hi := s.pc.isLt
    by_contra hn
    exact hne (Fin.ext (by omega))
  have hRange : 5≤(scanSlot s.pc).val ∧ (scanSlot s.pc).val<8 := by
    simp only [scanSlot]; omega
  have hLocal : scanLocal (scanSlot s.pc) hRange=s.pc := by
    apply Fin.ext
    simp only [scanLocal,scanSlot]
    omega
  obtain ⟨dir,hBranch,hHead,hRows⟩ := next_spec h
  have hCmd : (sweepDriver L).cmd (scanSlot s.pc)=(liftDriver L.block blockDriver).cmd s.pc := by
    dsimp only [sweepDriver]
    rw [dif_pos hRange,hLocal]
  have hBr (f : Bool) (inp : InputSymbol) :
      (sweepDriver L).branch (scanSlot s.pc) f inp a =
        liftScanJump ((liftDriver L.block blockDriver).branch s.pc f inp a) := by
    dsimp only [sweepDriver]
    rw [dif_pos hRange,hLocal]
  simp only [nextLive,scanSnapshot,hCmd,hBr,hBranch,liftScanJump,hHead,Option.map_some,hRows]
  rfl

private theorem promote_scan {C N : ℕ} (L : SweepLayout C) (x : Fin N→Bool)
    {s t : Snapshot C 4 N} {as : List (Fin 1)} (h : Until (liftDriver L.block blockDriver) x blockDone s as t)
    {u : Snapshot C 11 N} {bs : List (Fin 1)} (hTail : Until (sweepDriver L) x sweepStop (scanSnapshot t) bs u) :
    Until (sweepDriver L) x sweepStop (scanSnapshot s) (as++bs) u := by
  induction h with
  | done => exact hTail
  | @more s t _ a as hs ht _ ih =>
    have hRun := scan_next L x s t a hs ht
    have hStop : sweepStop (scanSnapshot s).pc=false := by
      apply decide_eq_false
      change ¬9≤5+s.pc.val
      have := s.pc.isLt
      omega
    exact .more hStop hRun (ih hTail)

private theorem embedded_raw_block {C N : ℕ} (sel : Fin 4↪Fin C)
    (x : Fin N→Bool) (pos w : ℕ) (i : Fin (N+2)) (ws : List (Row C))
    (hPos : i.val=pos+1) (hEnd : pos+w≤N)
    (hZero : value (column (sel 0) ws)=0) (hCount : value (column (sel 1) ws)=w)
    (hOne : value (column (sel 2) ws)=1) (hAcc : value (column (sel 3) ws)=0) (hFit : w<ws.length) :
    ∃ as out j, as.length≤3*w+1 ∧
      Until (liftDriver sel blockDriver) x blockDone ⟨0,i,ws⟩ as ⟨3,j,out⟩ ∧
      value (column (sel 3) out)=inputBlock x pos w ∧ j.val=pos+w+1 ∧
      column (sel 0) out=column (sel 0) ws ∧
      ∀ k,k∉Set.range sel → column k out=column k ws := by
  let small := smallRows sel ws
  have hPow : 2^w<2^small.length := by
    rw [smallRows_length]; exact Nat.pow_lt_pow_right (by decide) hFit
  obtain ⟨as,out,j,ha,hR,hV,hJ⟩ := block_until x pos w i small 1 0 hPos hEnd
    (by simpa only [small,select_column] using hZero) (by simpa only [small,select_column] using hCount)
    (by simpa only [small,select_column] using hOne) (by simpa only [small,select_column] using hAcc)
    (by simpa only [Nat.one_mul] using hPow)
    (by simpa only [Nat.one_mul,Nat.zero_add] using (input_block_fits_width x pos w).trans hPow)
  obtain ⟨⟨pc,dest,rows⟩,hRun,hProj,hFrame⟩ := lift_until sel blockDriver x blockDone hR ⟨0,i,ws⟩ rfl
  have hp : pc=3 := congrArg Snapshot.pc hProj
  have hj : dest=j := congrArg Snapshot.inputHead hProj
  have hRows : smallRows sel rows=out := congrArg Snapshot.rows hProj
  subst pc
  subst dest
  have h0 := block_preserves_zero hR.live
  rw [←hRows,select_column,select_column] at h0
  rw [←hRows,select_column,Nat.one_mul,Nat.zero_add] at hV
  exact ⟨as,rows,j,ha,hRun,hV,hJ,h0,hFrame⟩


private def sweepFrame {C : ℕ} (L : SweepLayout C) (before after : List (Row C)) : Prop :=
  column (L.block 0) after=column (L.block 0) before ∧
  ∀ k,k≠L.remaining → k∉Set.range L.block → column k after=column k before

private theorem sweep_frame_trans {C : ℕ} {L : SweepLayout C} {s t u : List (Row C)}
    (h : sweepFrame L s t) (g : sweepFrame L t u) : sweepFrame L s u :=
  ⟨g.1.trans h.1,fun k hk hr => (g.2 k hk hr).trans (h.2 k hk hr)⟩

private theorem sweep_frame_step {C : ℕ} (L : SweepLayout C) (ws : List (Row C))
    (m : Register.Mode) (a b : Fin C) (f : Bool) (hz : L.block 0≠b)
    (hb : b=L.remaining ∨ b∈Set.range L.block) :
    sweepFrame L ws (evaluate m a b f ws).2 := by
  refine ⟨other_column m a b (L.block 0) f ws hz,?_⟩
  intro k hk hOut
  apply other_column
  intro h
  exact hb.elim (fun he => hk (h.trans he)) (fun he => hOut (h.symm ▸ he))

private theorem sweep_check_borrow {C : ℕ} (L : SweepLayout C) (ws : List (Row C)) :
    (evaluate .subtract L.states (L.block 3) false ws).1=true ↔
      value (column (L.block 3) ws)<value (column L.states ws) := by
  rw [eval_flag,Register.subtract_borrow_iff,left_pair,right_pair]
  simp [Register.bit]

private theorem sweep_test_debit {C N : ℕ} (L : SweepLayout C) (x : Fin N→Bool)
    (start count n w : ℕ) (i : Fin (N+2)) (ws : List (Row C))
    (hPos : i.val=start*w+1) (hEnd : (start+count)*w≤N)
    (hZero : value (column (L.block 0) ws)=0)
    (hCount : value (column L.remaining ws)=count)
    (hStates : value (column L.states ws)=n)
    (hWidth : value (column L.width ws)=w) (hFit : w<ws.length) :
    ∃ as out j good,
      as.length≤(3*w+7)*count+1 ∧
      Until (sweepDriver L) x sweepStop ⟨0,i,ws⟩ as ⟨sweepResult good,j,out⟩ ∧
      (good=true ↔ CellsFrom x n w start count) ∧
      (good=true → j.val=(start+count)*w+1) ∧ sweepFrame L ws out := by
  induction count generalizing start i ws with
  | zero =>
    let q := evaluate .subtract (L.block 0) L.remaining true ws
    have hF : q.1=true := (bank_borrow_iff (L.block 0) L.remaining ws hZero).mpr hCount
    have hStep : nextLive (sweepDriver L) x ⟨0,i,ws⟩ 0=some ⟨sweepResult true,i,q.2⟩ := by
      simp [nextLive,sweepDriver,sweepResult,Command.effect,decreaseCommand,move,
        ←show q=evaluate .subtract (L.block 0) L.remaining true ws from rfl,hF]
    exact ⟨[0],q.2,i,true,by simp,.more rfl hStep (.done rfl),
      by simp [CellsFrom],by simpa using hPos,
      sweep_frame_step L ws .subtract _ _ true (away L.remainingOut 0).symm (.inl rfl)⟩
  | succ count ih =>
    let q := evaluate .subtract (L.block 0) L.remaining true ws
    let r := (evaluate .copy L.width (L.block 1) false q.2).2
    let s := (evaluate .copy (L.block 0) (L.block 2) false r).2
    let t := (evaluate .add (L.block 0) (L.block 2) true s).2
    let u := (evaluate .copy (L.block 0) (L.block 3) false t).2
    have hq : q.1=false ∧ value (column L.remaining q.2)+1=count+1 := by
      simpa only [hCount] using survey_decrease_exact (L.block 0) L.remaining ws hZero (by omega)
    have hKeepQ := sweep_frame_step L ws .subtract (L.block 0) L.remaining true (away L.remainingOut 0).symm (.inl rfl)
    have hKeepR := sweep_frame_trans hKeepQ
      (sweep_frame_step L q.2 .copy L.width (L.block 1) false (fun h => by
        have := L.block.injective h; contradiction) (.inr ⟨1,rfl⟩))
    have hKeepS := sweep_frame_trans hKeepR
      (sweep_frame_step L r .copy (L.block 0) (L.block 2) false (fun h => by
        have := L.block.injective h; contradiction) (.inr ⟨2,rfl⟩))
    have hKeepT := sweep_frame_trans hKeepS
      (sweep_frame_step L s .add (L.block 0) (L.block 2) true (fun h => by
        have := L.block.injective h; contradiction) (.inr ⟨2,rfl⟩))
    have hKeepU := sweep_frame_trans hKeepT
      (sweep_frame_step L t .copy (L.block 0) (L.block 3) false (fun h => by
        have := L.block.injective h; contradiction) (.inr ⟨3,rfl⟩))
    have hLenQ : q.2.length=ws.length := eval_length ..
    have hLenR : r.length=ws.length := (eval_length ..).trans hLenQ
    have hLenS : s.length=ws.length := (eval_length ..).trans hLenR
    have hLenT : t.length=ws.length := (eval_length ..).trans hLenS
    have hLenU : u.length=ws.length := (eval_length ..).trans hLenT
    have hR1 : value (column (L.block 1) r)=w := by
      rw [copy_destination,hKeepQ.2 L.width L.widthRemain L.widthOut,hWidth]
    have hS2 : value (column (L.block 2) s)=0 := by
      rw [copy_destination,hKeepR.1,hZero]
    have hT2 : value (column (L.block 2) t)=1 := by
      have hz := (congrArg value hKeepS.1).trans hZero
      have hh := survey_increase_exact (L.block 0) (L.block 2) s hz
        (by rw [hS2,hLenS]; exact Nat.one_lt_two_pow (by omega))
      exact hh.2.trans (congrArg (·+1) hS2)
    have hU1 : value (column (L.block 1) u)=w := by
      rw [other_column .copy (L.block 0) (L.block 3) (L.block 1) false t (fun he => by
          have := L.block.injective he; contradiction),
        other_column .add (L.block 0) (L.block 2) (L.block 1) true s (fun he => by
          have := L.block.injective he; contradiction),
        other_column .copy (L.block 0) (L.block 2) (L.block 1) false r (fun he => by
          have := L.block.injective he; contradiction),hR1]
    have hU2 : value (column (L.block 2) u)=1 := by
      rw [other_column .copy (L.block 0) (L.block 3) (L.block 2) false t (fun he => by
        have := L.block.injective he; contradiction),hT2]
    have hU3 : value (column (L.block 3) u)=0 := by
      rw [copy_destination,hKeepT.1,hZero]
    have hUcount : value (column L.remaining u)=count := by
      rw [other_column .copy (L.block 0) (L.block 3) L.remaining false t (away L.remainingOut 3),
        other_column .add (L.block 0) (L.block 2) L.remaining true s (away L.remainingOut 2),
        other_column .copy (L.block 0) (L.block 2) L.remaining false r (away L.remainingOut 2),
        other_column .copy L.width (L.block 1) L.remaining false q.2 (away L.remainingOut 1)]
      have h := hq.2
      omega
    have hOne : start*w+w≤N := by
      have he : (start+1)*w≤(start+(count+1))*w := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,Nat.one_mul] at he
      exact he.trans hEnd
    obtain ⟨bs,v,j,hTime,hScan,hVal,hJ,hZV,hKeepV⟩ := embedded_raw_block L.block x (start*w) w i u
      hPos hOne ((congrArg value hKeepU.1).trans hZero) hU1 hU2 hU3 (by rwa [hLenU])
    let z := evaluate .subtract L.states (L.block 3) false v
    have hKeepV' : sweepFrame L ws v :=
      sweep_frame_trans hKeepU ⟨hZV,fun k _ hk => hKeepV k hk⟩
    have hKeepZ := sweep_frame_trans hKeepV'
      (sweep_frame_step L v .subtract L.states (L.block 3) false (fun h => by
        have := L.block.injective h; contradiction) (.inr ⟨3,rfl⟩))
    have hTest : z.1=true ↔ inputBlock x (start*w) w<n := by
      have h := sweep_check_borrow L v
      rw [hVal,hKeepV'.2 L.states L.statesRemain L.statesOut,hStates] at h
      exact h
    have hS0 : nextLive (sweepDriver L) x ⟨0,i,ws⟩ 0=some ⟨1,i,q.2⟩ := by
      simp [nextLive,sweepDriver,Command.effect,decreaseCommand,move,
        ←show q=evaluate .subtract (L.block 0) L.remaining true ws from rfl,hq.1]
    have hS1 : nextLive (sweepDriver L) x ⟨1,i,q.2⟩ 0=some ⟨2,i,r⟩ := by
      simp [nextLive,sweepDriver,Command.effect,r,move]
    have hS2 : nextLive (sweepDriver L) x ⟨2,i,r⟩ 0=some ⟨3,i,s⟩ := by
      simp [nextLive,sweepDriver,Command.effect,s,move]
    have hS3 : nextLive (sweepDriver L) x ⟨3,i,s⟩ 0=some ⟨4,i,t⟩ := by
      rfl
    have hS4 : nextLive (sweepDriver L) x ⟨4,i,t⟩ 0=some (scanSnapshot ⟨0,i,u⟩) := by
      rfl
    have hS8 : nextLive (sweepDriver L) x (scanSnapshot ⟨3,j,v⟩) 0=
        some ⟨if z.1 then 0 else 10,j,z.2⟩ := by
      rfl
    have add_prefix {c : Snapshot C 11 N} {cs : List (Fin 1)}
        (hs : Until (sweepDriver L) x sweepStop (scanSnapshot ⟨3,j,v⟩) cs c) :
        Until (sweepDriver L) x sweepStop ⟨0,i,ws⟩ (0::0::0::0::0::(bs++cs)) c :=
      .more rfl hS0 (.more rfl hS1 (.more rfl hS2 (.more rfl hS3 (.more rfl hS4 (promote_scan L x hScan hs)))))
    cases hb : z.1 with
    | false =>
      rw [hb,if_neg (by decide : false≠true)] at hS8
      have hBad : ¬inputBlock x (start*w) w<n :=
        fun h => Bool.false_ne_true (hb.symm.trans (hTest.mpr h))
      refine ⟨_,z.2,j,false,?_,add_prefix (.more rfl hS8 (.done rfl)),?_,by simp,hKeepZ⟩
      · simp only [List.length_cons,List.length_append,List.length_nil,Nat.mul_succ]; omega
      · simp [cells_from_succ,hBad]
    | true =>
      rw [hb,if_pos rfl] at hS8
      have hValL := hTest.mp hb
      have hLenV : v.length=u.length := hScan.live.width
      have hLenZ : z.2.length=ws.length := (eval_length ..).trans (hLenV.trans hLenU)
      have hCountZ : value (column L.remaining z.2)=count := by
        rw [other_column .subtract L.states (L.block 3) L.remaining false _ (away L.remainingOut 3),
          hKeepV L.remaining L.remainingOut,hUcount]
      have hStatesZ := (congrArg value (hKeepZ.2 _ L.statesRemain L.statesOut)).trans hStates
      have hWidthZ := (congrArg value (hKeepZ.2 _ L.widthRemain L.widthOut)).trans hWidth
      have hZeroZ := (congrArg value hKeepZ.1).trans hZero
      have hJ' : j.val=(start+1)*w+1 := by rwa [Nat.add_mul,Nat.one_mul]
      have hEnd' : (start+1+count)*w≤N := by rwa [show start+1+count=start+(count+1) by omega]
      obtain ⟨cs,out,k,good,hTime',hEndRun,hExact,hCur,hFrame⟩ :=
        ih (start+1) j z.2 hJ' hEnd' hZeroZ hCountZ hStatesZ hWidthZ (by rwa [hLenZ])
      refine ⟨_,out,k,good,?_,add_prefix (.more rfl hS8 hEndRun),?_,?_,sweep_frame_trans hKeepZ hFrame⟩
      · simp only [List.length_cons,List.length_append,Nat.mul_succ]; omega
      · rw [hExact,cells_from_succ,and_iff_right hValL]
      · simpa only [show start+1+count=start+(count+1) by omega] using hCur

def sweepFlag {C : ℕ} (p : Fin (11*Wide.size C)) : Bool :=
  ((finProdFinEquiv (m:=11) (n:=Wide.size C)).symm p).1==9

theorem physical_cell_sweep_first {C N : ℕ} (L : SweepLayout C) (x : Fin N→Bool)
    (start count n w : ℕ) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hPos : i.val=start*w+1) (hEnd : (start+count)*w≤N)
    (hZero : value (column (L.block 0) ws)=0)
    (hCount : value (column L.remaining ws)=count)
    (hStates : value (column L.states ws)=n)
    (hWidth : value (column L.width ws)=w) (hFit : w<ws.length)
    (hLeft : t b=marker) (hRows : Rows t (b+1) ws) (hRight : t (b+1+C*ws.length)=marker) :
    let D := sweepDriver L
    let cap := b+1+C*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2))
      (pc : Fin (11*Wide.size C)),
      as.length≤((3*w+7)*count+1)*(4*(C*ws.length)+3) ∧
      FirstExit (drive D) x (nodeExit sweepStop) (driveStart D 0 i (b+1) t) as (some (some (pc,j,b+1,u))) ∧
      BoundedTrace (drive D) x cap (driveStart D 0 i (b+1) t) as ∧
      (sweepFlag pc=true ↔ CellsFrom x n w start count) ∧
      (sweepFlag pc=true → j.val=(start+count)*w+1) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      column (L.block 0) out=column (L.block 0) ws ∧
      ∀ k,k≠L.remaining → k∉Set.range L.block → column k out=column k ws := by
  let D := sweepDriver L
  obtain ⟨cs,zs,j,good,hTime,hExit,hOK,hPos',hKeep⟩ :=
    sweep_test_debit L x start count n w i ws hPos hEnd hZero hCount hStates hWidth hFit
  obtain ⟨as,u,hT,hB,hE,hData,hFrame⟩ := hExit.replay b t hLeft hRows hRight
  let p := sweepResult good
  let pc := drivePC (C:=C) p ((Wide.codec C).symm (ready (D.cmd p).src (D.cmd p).flag))
  have hOut : driveStart D p j (b+1) u=some (some (pc,j,b+1,u)) := rfl
  have hGood : sweepFlag pc=good := by cases good <;> simp [sweepFlag,pc,p,sweepResult,drivePC]
  have hLast : b+C*ws.length<b+1+C*ws.length := by omega
  refine ⟨as,u,zs,j,pc,hT.trans (Nat.mul_le_mul_right _ hTime),hOut ▸ hE,hB,
    by rw [hGood]; exact hOK,by rw [hGood]; exact hPos',hData,hExit.live.width,
    (hFrame b (.inl le_rfl)).trans hLeft,(hFrame (b+1+C*ws.length) (.inr hLast)).trans hRight,hKeep.1,hKeep.2⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
