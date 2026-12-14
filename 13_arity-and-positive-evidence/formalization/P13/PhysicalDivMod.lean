import P13.PhysicalTableRead.TwoTrackDriverFirstExit

/-! Physical mixed-radix decoding uses a deterministic div/mod
command. The failed subtraction is confined to a scratch column;
the last valid remainder is never overwritten. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev DivRow := Row 5

def divDriver : Driver 5 5 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.copy,1,2,false⟩
    else if p=1 then ⟨.subtract,0,2,false⟩
    else if p=2 then ⟨.copy,2,1,false⟩
    else if p=3 then ⟨.add,4,3,false⟩ else ⟨.copy,0,0,false⟩
  branch p f _ _ :=
    if p=0 then .next 1 .stay
    else if p=1 then .next (if f then 4 else 2) .stay
    else if p=2 then .next 3 .stay
    else if p=3 then .next 0 .stay else .accept

def divDone (p : Fin 5) : Bool := decide (p=4)

abbrev number (i : Fin 5) (ws : List DivRow) := value (column i ws)

private theorem number_lt (i : Fin 5) (ws : List DivRow) :
    number i ws<2^ws.length := by
  have h := TwoTrack.Counter.value_lt (column i ws)
  simpa [column] using h

private theorem sub_flag (ws : List DivRow) :
    (evaluate .subtract 0 2 false ws).1=true ↔ number 2 ws<number 0 ws := by
  have h := subtract_value (0 : Fin 5) 2 false ws
  change number 2 (evaluate .subtract 0 2 false ws).2+number 0 ws+Register.bit false=
    number 2 ws+2^ws.length*Register.bit (evaluate .subtract 0 2 false ws).1 at h
  have hV := number_lt 2 (evaluate .subtract 0 2 false ws).2
  rw [eval_length] at hV
  cases hf : (evaluate .subtract (0 : Fin 5) 2 false ws).1
  · simp only [hf,Register.bit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] at h ⊢
    exact ⟨False.elim,fun hlt => by omega⟩
  · rw [hf,show Register.bit false=0 by decide,show Register.bit true=1 by decide,Nat.add_zero,Nat.mul_one] at h
    exact ⟨fun _ => by omega,fun _ => rfl⟩

private theorem first_exit_read {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {exit : Fin q→Bool} {p u : Config q n} {as : List (Fin c)} (h : FirstExit M x exit p as u) :
    read (TwoTrack.step M x) p as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

private theorem sub_small (ws : List DivRow) (h : number 0 ws≤number 2 ws) :
    (evaluate .subtract 0 2 false ws).1=false ∧
      number 2 (evaluate .subtract 0 2 false ws).2 + number 0 ws=number 2 ws := by
  have hf : (evaluate .subtract (0 : Fin 5) 2 false ws).1=false := by
    cases hb : (evaluate .subtract (0 : Fin 5) 2 false ws).1
    · rfl
    · exact (Nat.not_lt_of_ge h ((sub_flag ws).mp hb)).elim
  exact ⟨hf,by simpa [hf,Register.bit] using subtract_value (0 : Fin 5) 2 false ws⟩

private theorem add_one (ws : List DivRow) (h1 : number 4 ws=1) (h : number 3 ws+1<2^ws.length) :
    number 3 (evaluate .add 4 3 false ws).2=number 3 ws+1 := by
  have hA := add_value (4 : Fin 5) 3 false ws
  change number 3 (evaluate .add 4 3 false ws).2+2^ws.length*Register.bit (evaluate .add 4 3 false ws).1=
    number 3 ws+number 4 ws+Register.bit false at hA
  rw [h1] at hA
  cases hb : (evaluate .add (4 : Fin 5) 3 false ws).1 <;>
    simp [hb,Register.bit] at hA <;> omega

theorem division_until {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2))
    (ws : List DivRow) (d q r : ℕ) (hr : r<d)
    (hD : number 0 ws=d) (hA : number 1 ws=q*d+r) (h1 : number 4 ws=1)
    (hFit : number 3 ws+q<2^ws.length) :
    ∃ out,Until divDriver input divDone ⟨0,i,ws⟩ (List.replicate (4*q+2) 0) ⟨4,i,out⟩ ∧
      number 1 out=r ∧ number 3 out=number 3 ws+q ∧
      column 0 out=column 0 ws ∧ column 4 out=column 4 ws := by
  induction q generalizing ws with
  | zero =>
    let w := (evaluate .copy (1 : Fin 5) 2 false ws).2
    let z := evaluate .subtract (0 : Fin 5) 2 false w
    have hW : number 2 w=r := by
      change value (column 2 (evaluate .copy 1 2 false ws).2)=r
      rw [copy_destination]
      simpa only [Nat.zero_mul,Nat.zero_add] using hA
    have hDiv : number 0 w=d := (congrArg value (other_column .copy 1 2 0 false ws (by decide))).trans hD
    have hZ : z.1=true := (sub_flag w).mpr (hW.symm ▸ hDiv.symm ▸ hr)
    have hStep : nextLive divDriver input ⟨0,i,ws⟩ 0=some ⟨1,i,w⟩ := by
      simp [nextLive,divDriver,Command.effect,move,w]
    have hStep' : nextLive divDriver input ⟨1,i,w⟩ 0=some ⟨4,i,z.2⟩ := by
      simp [nextLive,divDriver,Command.effect,move,z,←show z=evaluate .subtract 0 2 false w from rfl,hZ]
    have unchanged (k : Fin 5) (hk : k≠2) : column k z.2=column k ws :=
      (other_column .subtract 0 2 k false w hk).trans (other_column .copy 1 2 k false ws hk)
    refine ⟨z.2,.more rfl hStep (.more rfl hStep' (.done rfl)),?_,?_,unchanged 0 (by decide),unchanged 4 (by decide)⟩
    · rw [show number 1 z.2=number 1 ws from congrArg value (unchanged 1 (by decide))]
      simpa using hA
    · simpa using congrArg value (unchanged 3 (by decide))
  | succ q ih =>
    let w := (evaluate .copy (1 : Fin 5) 2 false ws).2
    let z := evaluate .subtract (0 : Fin 5) 2 false w
    let y := (evaluate .copy (2 : Fin 5) 1 false z.2).2
    let u := (evaluate .add (4 : Fin 5) 3 false y).2
    have hW : number 2 w=(q+1)*d+r := by
      change value (column 2 (evaluate .copy 1 2 false ws).2)=(q+1)*d+r
      rw [copy_destination]
      exact hA
    have hDiv : number 0 w=d := (congrArg value (other_column .copy 1 2 0 false ws (by decide))).trans hD
    have hLe : number 0 w≤number 2 w := by rw [hDiv,hW,Nat.succ_mul]; omega
    obtain ⟨hz,hR⟩ := sub_small w hLe
    change z.1=false at hz
    change number 2 z.2+number 0 w=number 2 w at hR
    have hR' : number 2 z.2=q*d+r := by rw [hW,hDiv,Nat.succ_mul] at hR; omega
    have hSource (k : Fin 5) (h₂ : k≠2) (h₁ : k≠1) : column k y=column k ws :=
      (other_column .copy 2 1 k false z.2 h₁).trans
        ((other_column .subtract 0 2 k false w h₂).trans (other_column .copy 1 2 k false ws h₂))
    have hLen : y.length=ws.length := by simp [y,z,w]
    have hyOne : number 4 y=1 := (congrArg value (hSource 4 (by decide) (by decide))).trans h1
    have hyQ : number 3 y=number 3 ws := congrArg value (hSource 3 (by decide) (by decide))
    have huQ : number 3 u=number 3 ws+1 := by
      rw [←hyQ]
      exact add_one y hyOne (by rw [hLen,hyQ]; omega)
    have huR : number 1 u=q*d+r := by
      change value (column 1 (evaluate .add 4 3 false y).2)=_
      rw [other_column .add 4 3 1 false y (by decide)]
      dsimp only [y]
      rw [copy_destination]
      exact hR'
    have hSave (k : Fin 5) (h₂ : k≠2) (h₁ : k≠1) (h₃ : k≠3) :
        column k u=column k ws := (other_column .add 4 3 k false y h₃).trans (hSource k h₂ h₁)
    have hUD := (congrArg value (hSave 0 (by decide) (by decide) (by decide))).trans hD
    have hUOne := (congrArg value (hSave 4 (by decide) (by decide) (by decide))).trans h1
    have hULen : u.length=ws.length := by simpa [u] using hLen
    have hStep : nextLive divDriver input ⟨0,i,ws⟩ 0=some ⟨1,i,w⟩ := by
      simp [nextLive,divDriver,Command.effect,move,w]
    have hStep1 : nextLive divDriver input ⟨1,i,w⟩ 0=some ⟨2,i,z.2⟩ := by
      simp [nextLive,divDriver,Command.effect,move,z,←show z=evaluate .subtract 0 2 false w from rfl,hz]
    have hStep2 : nextLive divDriver input ⟨2,i,z.2⟩ 0=some ⟨3,i,y⟩ := by
      simp [nextLive,divDriver,Command.effect,move,y]
    have hStep3 : nextLive divDriver input ⟨3,i,y⟩ 0=some ⟨0,i,u⟩ := by
      simp [nextLive,divDriver,Command.effect,move,u]
    obtain ⟨out,hOut,hRem,hQuot,hKeepD,hKeepOne⟩ :=
      ih u hUD huR hUOne (by rw [hULen,huQ]; omega)
    refine ⟨out,?_,hRem,?_,hKeepD.trans (hSave 0 (by decide) (by decide) (by decide)),
      hKeepOne.trans (hSave 4 (by decide) (by decide) (by decide))⟩
    · rw [show 4*(q+1)+2=(4*q+2)+1+1+1+1 by omega]
      exact .more rfl hStep (.more rfl hStep1 (.more rfl hStep2 (.more rfl hStep3 hOut)))
    · rw [hQuot,huQ]; omega

theorem compiled_division {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List DivRow) (hd : 0 < number 0 ws)
    (h1 : number 4 ws=1) (hFit : number 3 ws+number 1 ws/number 0 ws<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+5*ws.length)=marker) :
    let d := number 0 ws
    let x := number 1 ws
    let start := encode (driveStart divDriver 0 i (b+1) t)
    ∃ (xs : List (Fin 1)) (u : ℕ→Symbol) (out : List DivRow),
      xs.length≤4*((4*(x/d)+2)*(4*(5*ws.length)+3)) ∧
      Within (compile (drive divDriver)) input (2*(b+1+5*ws.length)+1) start xs ∧
      read (unboundedStep (compile (drive divDriver)) input) start xs =
        encode (driveStart divDriver 4 i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      number 1 out=x%d ∧ number 3 out=number 3 ws+x/d ∧
      column 0 out=column 0 ws ∧ column 4 out=column 4 ws ∧
      (∀ j,j≤b ∨ b+5*ws.length<j → u j=t j) := by
  let x := number 1 ws
  let d := number 0 ws
  have hv : x=x/d*d+x%d := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  obtain ⟨out,hex,hmod,hquot,hD,hI⟩ := division_until input i ws d (x/d) (x%d) (Nat.mod_lt _ hd) rfl hv h1 hFit
  obtain ⟨xs,u,hLen,hSpace,hRun,hRows,hFrame⟩ := hex.replay b t hl hw hr
  rw [List.length_replicate] at hLen
  refine ⟨expand xs,u,out,?_,hSpace.expand,?_,hRows,hex.live.width,hmod,hquot,hD,hI,hFrame⟩
  · rw [TwoTrack.Counter.expand_length]
    exact Nat.mul_le_mul_left _ hLen
  · rw [read_expand,first_exit_read hRun]

end P13.Diagnostics.Indexed.PhysicalAdapter
