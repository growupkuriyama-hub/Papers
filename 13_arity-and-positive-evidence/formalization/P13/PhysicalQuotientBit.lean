import P13.PhysicalDivMod
import P13.PhysicalTableRead.TwoTrackWideLookup

/-! After safe physical division by a precomputed power of two,
read the low quotient bit on the tape and leave it in finite
control. The bit is exactly the requested bit of the old word. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)

def probe : Source 12 1 where
  initial := 0
  action p _ x _ :=
    match p.val with
    | 0 => .next 1 x .stay .right
    | 1 => .next 2 x .stay .right
    | 2 => .next 3 x .stay .right
    | 3 => .next (if x.2 then 8 else 4) x .stay .stay
    | 4 => .next 5 x .stay .left
    | 5 => .next 6 x .stay .left
    | 6 => .next 7 x .stay .left
    | 8 => .next 9 x .stay .left
    | 9 => .next 10 x .stay .left
    | 10 => .next 11 x .stay .left
    | _ => .next p x .stay .stay

def probeEntry {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config 12 n :=
  some (some (0,i,b+1,t))

def observedBit {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (f : Bool) : Config 12 n :=
  some (some (if f then 11 else 7,i,b+1,t))

private def microTrace : List (Fin 1) := List.replicate 7 0

theorem probe_value {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (f : Bool) (h : (t (b+4)).2=f) :
    read (TwoTrack.step probe x) (probeEntry i b t) microTrace=observedBit i b t f := by
  cases f <;>
    simp [microTrace,List.replicate_succ,read_cons,probeEntry,observedBit,probe,TwoTrack.step,move,
      moveNat,Counter.put_same,h,Nat.add_assoc,read_nil]

theorem probe_bounded {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (f : Bool) (h : (t (b+4)).2=f) :
    BoundedTrace probe x (b+4) (probeEntry i b t) microTrace := by
  cases f <;>
    simp only [microTrace,List.replicate_succ,List.replicate_zero,probeEntry] <;>
    repeat' (first | apply BoundedTrace.cons | apply BoundedTrace.nil) <;>
    simp [probe,TwoTrack.step,TwoTrack.head,move,moveNat,Counter.put_same,h,Nat.add_assoc]

private theorem trace_weaken {q n c k l : ℕ} {m : Source q c} {x : Fin n→Bool}
    {p : Config q n} {as : List (Fin c)} (H : BoundedTrace m x k p as) (Hle : k≤l) :
    BoundedTrace m x l p as := by
  induction H with
  | nil h => exact .nil (h.trans Hle)
  | cons h _ ih => exact .cons (h.trans Hle) ih

def quotientBitProgram : Source (5*Wide.size 5+12) 1 :=
  link (drive divDriver) probe (nodeExit divDone) (fun _ => 0)

def quotientBitEntry {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize (5*Wide.size 5+12)) n :=
  encode (mapConfig leftPC (driveStart divDriver 0 i (b+1) t))

def quotientBitResult {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (f : Bool) :
    UnboundedState (controlSize (5*Wide.size 5+12)) n :=
  encode (mapConfig rightPC (observedBit i b t f))

theorem compiled_packed_bit {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List DivRow) (j : ℕ)
    (hW : 0 < ws.length) (hD : number 0 ws=2^j) (hQ : number 3 ws=0)
    (h1 : number 4 ws=1)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+5*ws.length)=marker) :
    let x := number 1 ws
    let d := 2^j
    ∃ (xs : List (Fin 1)) (u : ℕ→Symbol) (out : List DivRow),
      xs.length≤4*((4*(x/d)+2)*(4*(5*ws.length)+3)+8) ∧
      Within (compile quotientBitProgram) input (2*(b+1+5*ws.length)+1) (quotientBitEntry i b t) xs ∧
      read (unboundedStep (compile quotientBitProgram) input) (quotientBitEntry i b t) xs =
        quotientBitResult i b u (x.testBit j) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      number 1 out=x%d ∧ number 3 out=x/d ∧
      (∀ k,k≤b ∨ b+5*ws.length<k → u k=t k) := by
  let x := number 1 ws
  let d := 2^j
  have hd : 0<d := Nat.two_pow_pos j
  have hv : x=x/d*d+x%d := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hValue := TwoTrack.Counter.value_lt (column 1 ws)
  have hX : x<2^ws.length := by simpa only [column,List.length_map] using hValue
  have hFit : number 3 ws+x/d<2^ws.length := by
    rw [hQ,Nat.zero_add]
    exact (Nat.div_le_self ..).trans_lt hX
  obtain ⟨out,hExec,hMod,hQuot,_,_⟩ := division_until input i ws d (x/d) (x%d) (Nat.mod_lt _ hd) hD hv h1 hFit
  rw [hQ,Nat.zero_add] at hQuot
  obtain ⟨as,u,hTime,hSpace,hExit,hRows,hFrame⟩ := hExec.replay b t hl hw hr
  rw [List.length_replicate] at hTime
  have hLen : out.length=ws.length := hExec.live.width
  have hOut : out≠[] := fun h => by simp [h] at hLen; omega
  have hData : (u (b+4)).2=x.testBit j := by
    cases out with
    | nil => exact (hOut rfl).elim
    | cons row rest =>
      cases hRows with
      | cons hRow _ =>
        have h := hRow (3 : Fin 5)
        change u (b+1+3)=payload (row 3) at h
        rw [show b+1+3=b+4 by omega,h]
        change row 3=x.testBit j
        have he : value (column 3 (row::rest))=x/d := hQuot
        rw [column,List.map_cons,value] at he
        rw [Nat.testBit_to_div_mod,←show d=2^j from rfl,←he]
        cases hp : row 3
        · have hMod : ((if row 3 then 1 else 0)+2*value (List.map (fun r => r 3) rest))%2=0 := by
            simp [hp]
          simp [hp,hMod]
        · have hMod : ((if row 3 then 1 else 0)+2*value (List.map (fun r => r 3) rest))%2=1 := by
            simp [hp]
          simp [hp,hMod]
  let resume := fun (_ : Fin (5*Wide.size 5)) => (0 : Fin 12)
  have hStart : resumeConfig resume (driveStart divDriver 4 i (b+1) u)=probeEntry i b u := rfl
  have hB : b+4≤b+1+5*ws.length := by omega
  have hTrace := probe_bounded input i b u (x.testBit j) hData
  have hTrace' := trace_weaken hTrace hB
  obtain ⟨hAll,hRead⟩ := hExit.chain_bounded (drive divDriver) probe (nodeExit divDone)
    resume input (0 : Fin 1) hSpace (hStart.symm ▸ hTrace')
  rw [hStart,probe_value input i b u _ hData] at hRead
  refine ⟨expand (as++0::microTrace),u,out,?_,hAll.expand,?_,hRows,hLen,hMod,hQuot,hFrame⟩
  · rw [TwoTrack.Counter.expand_length,List.length_append,List.length_cons]
    change 4*(as.length+(7+1))≤_
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hTime _)
  · exact (read_expand _ _ _ _).trans (congrArg encode hRead)

end P13.Diagnostics.Indexed.PhysicalAdapter
