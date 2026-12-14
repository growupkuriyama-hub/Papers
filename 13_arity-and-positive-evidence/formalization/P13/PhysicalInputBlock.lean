import P13.PhysicalTableRead.TwoTrackDriverFirstExit
import P13.PhysicalTableRead.TwoTrackWideSeek
import Mathlib.Tactic.Ring

/-! Read a consecutive block of ordinary input bits into a binary
register. This is the streaming load of a transition-table cell
after the address routine has positioned the input head. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def streamBit {n : ℕ} (x : Fin n→Bool) (p : ℕ) : Bool :=
  if h : p<n then x ⟨p,h⟩ else false

def inputBlock {n : ℕ} (x : Fin n→Bool) (p : ℕ) : ℕ→ℕ
  | 0 => 0
  | r+1 => (if streamBit x p then 1 else 0)+2*inputBlock x (p+1) r

theorem input_block_numeric {n : ℕ} (x : Fin n→Bool) (p bits v : ℕ)
    (hV : v<2^bits) (hBits : ∀ j,j<bits → streamBit x (p+j)=v.testBit j) :
    inputBlock x p bits=v := by
  induction bits generalizing p v with
  | zero =>
    change v<1 at hV
    have hv : v=0 := by omega
    rw [hv,inputBlock]
  | succ r ih =>
    have hv : v/2<2^r := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa only [Nat.pow_succ] using hV)
    have hTail : inputBlock x (p+1) r=v/2 := ih _ _ hv (fun j hj => by
      rw [show p+1+j=p+(j+1) by omega,hBits (j+1) (by omega),Nat.testBit_succ])
    have hZero := hBits 0 (Nat.succ_pos _)
    rw [Nat.add_zero,Nat.testBit_zero] at hZero
    have hLow : (if streamBit x p then 1 else 0)=v%2 := by
      rw [hZero]
      by_cases h : v%2=1
      · simp [h]
      · have h₂ : v%2=0 := by have := Nat.mod_lt v (by decide : 0<2); omega
        simp [h₂]
    rw [inputBlock,hLow,hTail,Nat.mod_add_div]

def blockDriver : Driver 4 4 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.subtract,0,1,true⟩
    else if p=1 then ⟨.add,2,3,false⟩
    else if p=2 then ⟨.add,2,2,false⟩
    else ⟨.copy,0,0,false⟩
  branch p f v _ :=
    if p=0 then
      if f then .next 3 .stay
      else match v with
        | .bit true => .next 1 .stay
        | .bit false => .next 2 .stay
        | _ => .reject
    else if p=1 then .next 2 .stay
    else if p=2 then .next 0 .right
    else .accept

def blockDone (p : Fin 4) : Bool := p=3

private theorem position_read {n : ℕ} (x : Fin n→Bool) {pos : ℕ} (h : pos<n) (i : Fin (n+2))
    (hi : i.val=pos+1) : readInput x i=.bit (streamBit x pos) := by
  have hNZ : i.val≠0 := by omega
  have hN : i.val≤n := by omega
  have hNext : pos+1≤n := by omega
  simp [readInput,streamBit,hi,hNZ,hN,h,hNext]

private theorem block_decrement (ws : List (Row 4)) (cnt : ℕ)
    (hZ : value (column 0 ws)=0) (hC : value (column 1 ws)=cnt+1) :
    let d := evaluate .subtract (0 : Fin 4) 1 true ws
    d.1=false ∧ value (column 1 d.2)=cnt := by
  let d := evaluate .subtract (0 : Fin 4) 1 true ws
  have hFlag : d.1=false := by
    cases hd : d.1
    · rfl
    · have hx := (bank_borrow_iff 0 1 ws hZ).mp hd
      omega
  have hV := subtract_value (0 : Fin 4) 1 true ws
  change value (column 1 d.2)+value (column 0 ws)+Register.bit true=
    value (column 1 ws)+2^ws.length*Register.bit d.1 at hV
  simp only [hFlag,hZ,hC,Register.bit,Bool.false_eq_true,if_false,if_true,Nat.mul_zero,Nat.add_zero] at hV
  refine ⟨hFlag,?_⟩
  dsimp only [d] at hV ⊢
  omega

private theorem block_add (a b : Fin 4) (ws : List (Row 4))
    (hFit : value (column b ws)+value (column a ws)<2^ws.length) :
    value (column b (evaluate .add a b false ws).2)=value (column b ws)+value (column a ws) := by
  have he := add_value a b false ws
  cases hb : (evaluate .add a b false ws).1 <;> simp [Register.bit,hb] at he <;> omega

private theorem block_prefix {n : ℕ} (x : Fin n→Bool)
    {p z u : Snapshot 4 4 n} {as bs : List (Fin 1)}
    (h : Until blockDriver x (fun p => p=2) p as z)
    (hTail : Until blockDriver x blockDone z bs u) :
    Until blockDriver x blockDone p (as++bs) u := by
  induction h with
  | done _ => exact hTail
  | @more p t z a w _ hStep _ ih =>
    have hp : p.pc≠3 := by
      intro h
      simp [nextLive,blockDriver,h] at hStep
    exact .more (by simp [blockDone,hp]) hStep (ih hTail)

theorem block_until {n : ℕ} (x : Fin n→Bool) (pos count : ℕ) (i : Fin (n+2))
    (ws : List (Row 4)) (scale acc : ℕ)
    (hPos : i.val=pos+1) (hRange : pos+count≤n)
    (hZero : value (column 0 ws)=0) (hCount : value (column 1 ws)=count)
    (hScale : value (column 2 ws)=scale) (hAcc : value (column 3 ws)=acc)
    (hRoomW : scale*2^count<2^ws.length)
    (hRoomA : acc+scale*inputBlock x pos count<2^ws.length) :
    ∃ (as : List (Fin 1)) (out : List (Row 4)) (j : Fin (n+2)),
      as.length≤3*count+1 ∧
      Until blockDriver x blockDone ⟨0,i,ws⟩ as ⟨3,j,out⟩ ∧
      value (column 3 out)=acc+scale*inputBlock x pos count ∧
      j.val=pos+count+1 := by
  induction count generalizing pos i ws scale acc with
  | zero =>
    let d := evaluate .subtract (0 : Fin 4) 1 true ws
    have hF : d.1=true := (bank_borrow_iff 0 1 ws hZero).mpr hCount
    have hNext : nextLive blockDriver x ⟨0,i,ws⟩ 0=some ⟨3,i,d.2⟩ := by
      simp [nextLive,blockDriver,Command.effect,hF,d,move]
    refine ⟨[0],d.2,i,by decide,.more rfl hNext (.done rfl),?_,by omega⟩
    rw [show column 3 d.2=column 3 ws from other_column .subtract 0 1 3 true ws (by decide),
      hAcc,inputBlock,Nat.mul_zero,Nat.add_zero]
  | succ r ih =>
    let d := evaluate .subtract (0 : Fin 4) 1 true ws
    let bit := streamBit x pos
    have hRead : readInput x i=.bit bit := position_read x (by omega) i hPos
    obtain ⟨hF,hRemaining⟩ := block_decrement ws r hZero hCount
    have hDL : d.2.length=ws.length := eval_length ..
    have hDS : value (column 2 d.2)=scale :=
      (congrArg value (other_column .subtract 0 1 2 true ws (by decide))).trans hScale
    have hDA : value (column 3 d.2)=acc :=
      (congrArg value (other_column .subtract 0 1 3 true ws (by decide))).trans hAcc
    have hDZ : value (column 0 d.2)=0 :=
      (congrArg value (other_column .subtract 0 1 0 true ws (by decide))).trans hZero
    have hCoe : scale*inputBlock x pos (r+1)=
        (if bit then scale else 0)+(scale+scale)*inputBlock x (pos+1) r := by
      rw [inputBlock]
      cases hb : bit <;> simp [←show bit=streamBit x pos from rfl,hb] <;> ring
    let v := if bit then (evaluate .add (2 : Fin 4) 3 false d.2).2 else d.2
    have hPrep : ∃ bs : List (Fin 1),bs.length≤2 ∧
        Until blockDriver x (fun p => p=2) ⟨0,i,ws⟩ bs ⟨2,i,v⟩ ∧
        v.length=ws.length ∧ value (column 0 v)=0 ∧ value (column 1 v)=r ∧
        value (column 2 v)=scale ∧ value (column 3 v)=acc+(if bit then scale else 0) := by
      cases hb : bit
      · have hStep : nextLive blockDriver x ⟨0,i,ws⟩ 0=some ⟨2,i,d.2⟩ := by
          simp [nextLive,blockDriver,Command.effect,hF,hRead,hb,d,move]
        simpa only [v,hb,if_false,Nat.add_zero] using
          (show ∃ bs : List (Fin 1),bs.length≤2 ∧
              Until blockDriver x (fun p => p=2) ⟨0,i,ws⟩ bs ⟨2,i,d.2⟩ ∧
              d.2.length=ws.length ∧ value (column 0 d.2)=0 ∧ value (column 1 d.2)=r ∧
              value (column 2 d.2)=scale ∧ value (column 3 d.2)=acc from
            ⟨[0],by decide,.more rfl hStep (.done rfl),hDL,hDZ,hRemaining,hDS,hDA⟩)
      · let u := (evaluate .add (2 : Fin 4) 3 false d.2).2
        have hV : v=u := by simp [v,hb,u]
        have hStep : nextLive blockDriver x ⟨0,i,ws⟩ 0=some ⟨1,i,d.2⟩ := by
          simp [nextLive,blockDriver,Command.effect,hF,hRead,hb,d,move]
        have hStep' : nextLive blockDriver x ⟨1,i,d.2⟩ 0=some ⟨2,i,u⟩ := by
          simp [nextLive,blockDriver,Command.effect,u,move]
        have hRoom : value (column 3 d.2)+value (column 2 d.2)<2^d.2.length := by
          rw [hDA,hDS,hDL]
          rw [hCoe] at hRoomA
          have hBitValue : (if bit then scale else 0)=scale := by simp [hb]
          rw [hBitValue] at hRoomA
          omega
        have hAV := block_add 2 3 d.2 hRoom
        change value (column 3 u)=_ at hAV
        rw [hDA,hDS] at hAV
        rw [hV]
        simp only [hb,if_pos rfl]
        exact ⟨[0,0],by decide,.more rfl hStep (.more rfl hStep' (.done rfl)),
          (eval_length ..).trans hDL, (congrArg value (other_column .add 2 3 0 false d.2 (by decide))).trans hDZ,
          (congrArg value (other_column .add 2 3 1 false d.2 (by decide))).trans hRemaining,
          (congrArg value (other_column .add 2 3 2 false d.2 (by decide))).trans hDS,hAV⟩
    obtain ⟨bs,hT,hBefore,hVL,hVZ,hVC,hVS,hVA⟩ := hPrep
    let u := (evaluate .add (2 : Fin 4) 2 false v).2
    let j : Fin (n+2) := ⟨pos+2,by omega⟩
    have hMove : move .right i=some j := by
      simp [move,hPos,j,show pos+1+1<n+2 by omega]
    have hStep : nextLive blockDriver x ⟨2,i,v⟩ 0=some ⟨0,j,u⟩ := by
      simp [nextLive,blockDriver,Command.effect,u,hMove]
    have hML : u.length=ws.length := (eval_length ..).trans hVL
    have hRoomDouble : value (column 2 v)+value (column 2 v)<2^v.length := by
      rw [hVS,hVL]
      have half : scale+scale≤scale*2^(r+1) := by
        have hp : (2:ℕ)^1≤2^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
        calc
          scale+scale=scale*2 := by omega
          _≤scale*2^(r+1) := Nat.mul_le_mul_left _ hp
      exact half.trans_lt hRoomW
    have hS := block_add 2 2 v hRoomDouble
    change value (column 2 u)=_ at hS
    rw [hVS] at hS
    have hZ' := (congrArg value (other_column .add 2 2 0 false v (by decide))).trans hVZ
    have hC' := (congrArg value (other_column .add 2 2 1 false v (by decide))).trans hVC
    have hA' := (congrArg value (other_column .add 2 2 3 false v (by decide))).trans hVA
    have hRW : (scale+scale)*2^r<2^u.length := by
      rw [hML]
      calc
        (scale+scale)*2^r=scale*2^(r+1) := by rw [Nat.pow_succ]; ring
        _<2^ws.length := hRoomW
    have hRA : acc+(if bit then scale else 0)+(scale+scale)*inputBlock x (pos+1) r<2^u.length := by
      rw [hML]
      rw [hCoe] at hRoomA
      omega
    obtain ⟨cs,finalRows,q,hCT,hRun,hVal,hQ⟩ := ih (pos+1) j u (scale+scale)
      (acc+(if bit then scale else 0)) rfl (by omega) hZ' hC' hS hA' hRW hRA
    have hJoin : Until blockDriver x blockDone ⟨0,i,ws⟩ (bs++0::cs) ⟨3,q,finalRows⟩ :=
      block_prefix x hBefore (.more rfl hStep hRun)
    refine ⟨bs++0::cs,finalRows,q,?_,hJoin,?_,by omega⟩
    · simp only [List.length_append,List.length_cons]; omega
    · rw [hVal,hCoe]
      omega

theorem block_preserves_zero {n : ℕ} {x : Fin n→Bool} {p u : Snapshot 4 4 n}
    {as : List (Fin 1)} (h : LiveRun blockDriver x p as u) : column 0 u.rows=column 0 p.rows := by
  induction h with
  | nil => rfl
  | @cons p z u a ws hStep _ ih =>
    have hpc : p.pc≠3 := by
      intro h
      simp [nextLive,blockDriver,h] at hStep
    have hn : (0 : Fin 4)≠(blockDriver.cmd p.pc).dst :=
      (by decide : ∀ j : Fin 4,j≠3→(0 : Fin 4)≠(blockDriver.cmd j).dst) p.pc hpc
    obtain ⟨_,_,_,he⟩ := next_spec hStep
    exact ih.trans (he.symm ▸ other_column (blockDriver.cmd p.pc).mode (blockDriver.cmd p.pc).src
      (blockDriver.cmd p.pc).dst 0 (blockDriver.cmd p.pc).flag p.rows hn)

theorem input_block_first {n : ℕ} (x : Fin n→Bool) (pos count : ℕ) (i : Fin (n+2))
    (base : ℕ) (t : ℕ→Symbol) (ws : List (Row 4)) (scale acc : ℕ)
    (hPos : i.val=pos+1) (hRange : pos+count≤n)
    (hZero : value (column 0 ws)=0) (hCount : value (column 1 ws)=count)
    (hScale : value (column 2 ws)=scale) (hAcc : value (column 3 ws)=acc)
    (hRoomW : scale*2^count<2^ws.length)
    (hRoomA : acc+scale*inputBlock x pos count<2^ws.length)
    (hl : t base=marker) (hRows : Rows t (base+1) ws) (hr : t (base+1+4*ws.length)=marker) :
    let M := drive blockDriver
    let start := driveStart blockDriver 0 i (base+1) t
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 4)) (j : Fin (n+2)),
      as.length≤(3*count+1)*(4*(4*ws.length)+3) ∧
      BoundedTrace M x (base+1+4*ws.length) start as ∧
      FirstExit M x (nodeExit blockDone) start as (driveStart blockDriver 3 j (base+1) u) ∧
      Rows u (base+1) out ∧ out.length=ws.length ∧
      value (column 3 out)=acc+scale*inputBlock x pos count ∧ j.val=pos+count+1 := by
  obtain ⟨exec,out,j,hTime,hR,hV,hJ⟩ :=
    block_until x pos count i ws scale acc hPos hRange hZero hCount hScale hAcc hRoomW hRoomA
  obtain ⟨as,u,hT,hS,hE,hData,_⟩ := hR.replay base t hl hRows hr
  exact ⟨as,u,out,j,hT.trans (Nat.mul_le_mul_right _ hTime),hS,hE,hData,hR.live.width,hV,hJ⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
