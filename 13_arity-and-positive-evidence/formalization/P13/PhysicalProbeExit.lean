import P13.PhysicalColumnProbe

/-! Certify the exact legal continuation of the bit probe. Entering
a backward-reading control is not enough: the caller can learn the
bit only at the return position. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

def probeExit (r : ℕ) (p : Fin (ProbeWidth r)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => false
  | .inr s => decide ((backCodec r s).1.val=r)

theorem exit_forward {n r : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (p : Fin (r+1)) :
    atExit (probeExit r) (probeForward i b t p)=false := by
  simp [atExit,probeForward,probeExit,leftPC]

theorem exit_backward {n r : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (f : Bool) (p : Fin (r+1)) :
    atExit (probeExit r) (probeBackward i b t f p)=decide (p.val=r) := by
  simp [atExit,probeBackward,probeExit,backPC,rightPC]

def probeFlag (r : ℕ) (p : Fin (ProbeWidth r)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => false
  | .inr s => (backCodec r s).2

theorem probeFlag_back {r : ℕ} (p : Fin (r+1)) (f : Bool) : probeFlag r (backPC p f)=f := by
  simp [probeFlag,backPC,rightPC]

private theorem forward_before {n r : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (k : Fin (r+1)) :
    BeforeExit (columnProbe r) x (probeExit r) (probeForward i b t k)
      (List.replicate (r-k.val) 0) (probeForward i b t (Fin.last r)) := by
  generalize he : r-k.val=v
  induction v generalizing k with
  | zero =>
    have hk : k=Fin.last r := Fin.ext (by have := k.isLt; simp; omega)
    subst k
    exact .nil _
  | succ m ih =>
    have h : k.val < r := by omega
    let p : Fin (r+1) := ⟨k.val+1,by omega⟩
    have hs : TwoTrack.step (columnProbe r) x (probeForward i b t k) 0=probeForward i b t p := by
      simp [TwoTrack.step,probeForward,columnProbe,leftPC,h,move,moveNat,Counter.put_same,p,Nat.add_assoc]
    apply BeforeExit.cons (exit_forward i b t k)
    rw [hs]
    exact ih p (by dsimp [p]; omega)

private theorem backward_first {n r : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (f : Bool) (k : Fin (r+1)) :
    FirstExit (columnProbe r) x (probeExit r) (probeBackward i b t f k)
      (List.replicate (r-k.val) 0) (probeBackward i b t f (Fin.last r)) := by
  generalize he : r-k.val=v
  induction v generalizing k with
  | zero =>
    have hk : k=Fin.last r := Fin.ext (by have := k.isLt; simp; omega)
    subst k
    exact .done (by rw [exit_backward]; simp)
  | succ m ih =>
    have h : k.val < r := by omega
    let p : Fin (r+1) := ⟨k.val+1,by omega⟩
    have hNo : b+1+r-k.val≠0 := by omega
    have hs : TwoTrack.step (columnProbe r) x (probeBackward i b t f k) 0=probeBackward i b t f p := by
      simp [TwoTrack.step,probeBackward,columnProbe,backPC,rightPC,h,move,moveNat,hNo,Counter.put_same,p]
      omega
    apply FirstExit.more (show atExit (probeExit r) (probeBackward i b t f k)=false from
      by rw [exit_backward]; simp [ne_of_lt h])
    rw [hs]
    exact ih p (by dsimp [p]; omega)

theorem before_then_first {q c n : ℕ} {M : Source q c} {input : Fin n→Bool}
    {exit : Fin q→Bool} {p s t : Config q n} {u v : List (Fin c)}
    (H : BeforeExit M input exit p u s) (J : FirstExit M input exit s v t) :
    FirstExit M input exit p (u++v) t := by
  induction H with
  | nil => exact J
  | cons h _ ih => exact .more h (ih J)

theorem probe_first_exit {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b r : ℕ) (t : ℕ→Symbol) :
    FirstExit (columnProbe r) x (probeExit r) (probeForward i b t 0)
      (List.replicate (2*r+1) 0) (probeBackward i b t ((t (b+1+r)).2) (Fin.last r)) := by
  have hF := forward_before x i b t (0 : Fin (r+1))
  have hB := backward_first x i b t ((t (b+1+r)).2) (0 : Fin (r+1))
  simp only [Fin.val_zero,Nat.sub_zero] at hF hB
  have hs : TwoTrack.step (columnProbe r) x (probeForward i b t (Fin.last r)) 0 =
      probeBackward i b t ((t (b+1+r)).2) 0 := by
    simp [TwoTrack.step,probeForward,probeBackward,columnProbe,leftPC,move,moveNat,Counter.put_same]
  rw [show 2*r+1=r+(r+1) by omega,List.replicate_add,List.replicate_succ]
  exact before_then_first hF (.more (exit_forward i b t _) (hs.symm ▸ hB))

end P13.Diagnostics.Indexed.PhysicalAdapter
