import P13.PhysicalTableRead.TwoTrackDriverFirstExit
import P13.PhysicalTableRead.TwoTrackWideSeek

/-! Compute the mask 2^j from a physical binary index register.
Repeated doubling uses the checked same-column addition sweep.
The index scratch wraps only at the final zero test. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev PowRow := Row 3
abbrev pvalue (i : Fin 3) (w : List PowRow) := value (column i w)

def maskDriver : Driver 3 3 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.subtract,0,1,true⟩
    else if p=1 then ⟨.add,2,2,false⟩ else ⟨.copy,0,0,false⟩
  branch p f _ _ :=
    if p=0 then .next (if f then 2 else 1) .stay
    else if p=1 then .next 0 .stay else .accept

def maskDone (p : Fin 3) : Bool := decide (p=2)

private theorem doubled (ws : List PowRow) (h : pvalue 2 ws*2<2^ws.length) :
    pvalue 2 (evaluate .add 2 2 false ws).2=pvalue 2 ws*2 := by
  have hA := add_value (2 : Fin 3) 2 false ws
  change pvalue 2 (evaluate .add 2 2 false ws).2+2^ws.length*Register.bit (evaluate .add 2 2 false ws).1=
    pvalue 2 ws+pvalue 2 ws+Register.bit false at hA
  cases hB : (evaluate .add (2 : Fin 3) 2 false ws).1 <;>
    simp [hB,Register.bit] at hA <;> omega

theorem mask_until {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2)) (w : List PowRow) (j : ℕ)
    (h0 : pvalue 0 w=0) (hj : pvalue 1 w=j) (hfit : pvalue 2 w*2^j<2^w.length) :
    ∃ u,Until maskDriver input maskDone ⟨0,i,w⟩ (List.replicate (2*j+1) 0) ⟨2,i,u⟩ ∧
      pvalue 2 u=pvalue 2 w*2^j ∧ column 0 u=column 0 w := by
  induction j generalizing w with
  | zero =>
    let z := evaluate .subtract (0 : Fin 3) 1 true w
    have hFlag : z.1=true := (bank_borrow_iff 0 1 w h0).mpr hj
    have hStep : nextLive maskDriver input ⟨0,i,w⟩ 0=some ⟨2,i,z.2⟩ := by
      simp [nextLive,maskDriver,Command.effect,move,z,←show z=evaluate .subtract 0 1 true w from rfl,hFlag]
    refine ⟨z.2,.more rfl hStep (.done rfl),?_,other_column .subtract 0 1 0 true w (by decide)⟩
    simpa using congrArg value (other_column .subtract (0 : Fin 3) 1 2 true w (by decide))
  | succ j ih =>
    let z := evaluate .subtract (0 : Fin 3) 1 true w
    let y := (evaluate .add (2 : Fin 3) 2 false z.2).2
    have hFlag : z.1=false := by
      cases h : z.1
      · rfl
      · have hz := (bank_borrow_iff 0 1 w h0).mp h
        change pvalue 1 w=0 at hz
        omega
    have hA := subtract_value (0 : Fin 3) 1 true w
    change pvalue 1 z.2+pvalue 0 w+Register.bit true=pvalue 1 w+2^w.length*Register.bit z.1 at hA
    rw [h0,hj,hFlag] at hA
    have hDecr : pvalue 1 z.2=j := by simp [Register.bit] at hA; omega
    have hKeep : pvalue 2 z.2=pvalue 2 w :=
      congrArg value (other_column .subtract 0 1 2 true w (by decide))
    have hZlen : z.2.length=w.length := eval_length ..
    have hDbl : pvalue 2 y=pvalue 2 w*2 := by
      rw [←hKeep]
      apply doubled
      rw [hKeep,hZlen]
      have hPow : 2≤(2:ℕ)^(j+1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
      exact (Nat.mul_le_mul_left _ hPow).trans_lt hfit
    have hYlen : y.length=w.length := (eval_length ..).trans hZlen
    have hZero : column 0 y=column 0 w :=
      (other_column .add 2 2 0 false z.2 (by decide)).trans (other_column .subtract 0 1 0 true w (by decide))
    have hY0 : pvalue 0 y=0 := (congrArg value hZero).trans h0
    have hY1 : pvalue 1 y=j := (congrArg value (other_column .add 2 2 1 false z.2 (by decide))).trans hDecr
    have hYfit : pvalue 2 y*2^j<2^y.length := by
      rw [hYlen,hDbl,mul_assoc,Nat.mul_comm 2 (2^j),←pow_succ]
      exact hfit
    have hStep : nextLive maskDriver input ⟨0,i,w⟩ 0=some ⟨1,i,z.2⟩ := by
      simp [nextLive,maskDriver,Command.effect,move,z,←show z=evaluate .subtract 0 1 true w from rfl,hFlag]
    have hStep' : nextLive maskDriver input ⟨1,i,z.2⟩ 0=some ⟨0,i,y⟩ := by
      simp [nextLive,maskDriver,Command.effect,move,y]
    obtain ⟨u,hRun,hOut,hU0⟩ := ih y hY0 hY1 hYfit
    refine ⟨u,?_,?_,hU0.trans hZero⟩
    · rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega]
      exact .more rfl hStep (.more rfl hStep' hRun)
    · rw [hOut,hDbl,mul_assoc,Nat.mul_comm 2 (2^j),←pow_succ]

private theorem first_exit_value {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {exit : Fin q→Bool} {p u : Config q n} {as : List (Fin c)} (h : FirstExit M x exit p as u) :
    read (TwoTrack.step M x) p as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem compiled_mask {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (w : List PowRow) (j : ℕ)
    (h0 : pvalue 0 w=0) (hj : pvalue 1 w=j) (h2 : pvalue 2 w=1) (hFit : j<w.length)
    (hl : t b=marker) (hw : Rows t (b+1) w) (hr : t (b+1+3*w.length)=marker) :
    let start := encode (driveStart maskDriver 0 i (b+1) t)
    ∃ (xs : List (Fin 1)) (u : ℕ→Symbol) (out : List PowRow),
      xs.length≤4*((2*j+1)*(4*(3*w.length)+3)) ∧
      Within (compile (drive maskDriver)) input (2*(b+1+3*w.length)+1) start xs ∧
      read (unboundedStep (compile (drive maskDriver)) input) start xs =
        encode (driveStart maskDriver 2 i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=w.length ∧
      pvalue 2 out=2^j ∧ column 0 out=column 0 w ∧
      (∀ k,k≤b ∨ b+3*w.length<k → u k=t k) := by
  have hF : pvalue 2 w*2^j<2^w.length := by
    rw [h2,Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hFit
  obtain ⟨out,hA,hValue,hZero⟩ := mask_until input i w j h0 hj hF
  obtain ⟨xs,u,hL,hSp,hR,hRows,hFrame⟩ := hA.replay b t hl hw hr
  rw [List.length_replicate] at hL
  refine ⟨expand xs,u,out,?_,hSp.expand,?_,hRows,hA.live.width,?_,hZero,hFrame⟩
  · rw [TwoTrack.Counter.expand_length]
    exact Nat.mul_le_mul_left _ hL
  · rw [read_expand,first_exit_value hR]
  · rw [hValue,h2,Nat.one_mul]

end P13.Diagnostics.Indexed.PhysicalAdapter
