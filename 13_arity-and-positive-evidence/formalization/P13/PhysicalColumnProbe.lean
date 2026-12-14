import P13.PhysicalBankEmbedding
import P13.PhysicalTableRead.TwoTrackWideLookup

/-! Read the first bit of any statically chosen bank column.
The fixed-control command visits only that row's prefix, leaves
every work-tape cell unchanged, and returns to the row origin. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack

abbrev ProbeWidth (r : ℕ) := (r+1)+((r+1)*2)

def backCodec (r : ℕ) : Fin ((r+1)*2) ≃ Fin (r+1)×Bool :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)

def backPC {r : ℕ} (p : Fin (r+1)) (f : Bool) : Fin (ProbeWidth r) :=
  rightPC ((backCodec r).symm (p,f))

def columnProbe (r : ℕ) : Source (ProbeWidth r) 1 where
  initial := leftPC 0
  action p _ b _ :=
    match finSumFinEquiv.symm p with
    | .inl k =>
      if h : k.val < r then .next (leftPC ⟨k.val+1,by omega⟩) b .stay .right
      else .next (backPC (0 : Fin (r+1)) b.2) b .stay .stay
    | .inr k =>
      let (j,f) := backCodec r k
      if h : j.val < r then .next (backPC ⟨j.val+1,by omega⟩ f) b .stay .left
      else .next p b .stay .stay

def probeForward {n r : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (k : Fin (r+1)) :
    Config (ProbeWidth r) n := some (some (leftPC k,i,b+1+k.val,t))

def probeBackward {n r : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (f : Bool)
    (k : Fin (r+1)) : Config (ProbeWidth r) n :=
  some (some (backPC k f,i,b+1+r-k.val,t))

private theorem forward_step {n r : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (k : Fin (r+1)) (h : k.val < r) :
    TwoTrack.step (columnProbe r) x (probeForward i b t k) 0 =
      probeForward i b t ⟨k.val+1,by omega⟩ := by
  simp [TwoTrack.step,probeForward,columnProbe,leftPC,h,move,moveNat,Counter.put_same,Nat.add_assoc]

private theorem forward_mid {n r : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    TwoTrack.step (columnProbe r) x (probeForward i b t (Fin.last r)) 0 =
      probeBackward i b t ((t (b+1+r)).2) 0 := by
  simp [TwoTrack.step,probeForward,probeBackward,columnProbe,leftPC,move,moveNat,Counter.put_same]

private theorem backward_step {n r : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (f : Bool) (k : Fin (r+1)) (h : k.val < r) :
    TwoTrack.step (columnProbe r) x (probeBackward i b t f k) 0 =
      probeBackward i b t f ⟨k.val+1,by omega⟩ := by
  have hNo : b+1+r-k.val≠0 := by omega
  simp [TwoTrack.step,probeBackward,columnProbe,backPC,rightPC,h,move,moveNat,hNo,Counter.put_same]
  omega

private theorem forward_trace {n r : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (k : Fin (r+1)) :
    let as := List.replicate (r-k.val) (0 : Fin 1)
    BoundedTrace (columnProbe r) x (b+1+r) (probeForward i b t k) as ∧
    read (TwoTrack.step (columnProbe r) x) (probeForward i b t k) as =
      probeForward i b t (Fin.last r) := by
  generalize h : r-k.val=v
  induction v generalizing k with
  | zero =>
    have hk : k=Fin.last r := Fin.ext (by simpa using Nat.le_antisymm (by have := k.isLt; omega) (by omega))
    subst k
    exact ⟨.nil le_rfl,rfl⟩
  | succ v ih =>
    have hk : k.val < r := by omega
    let j : Fin (r+1) := ⟨k.val+1,by omega⟩
    obtain ⟨hA,hB⟩ := ih j (by dsimp [j]; omega)
    simp only [List.replicate_succ,List.replicate_zero,read_cons,forward_step x i b t k hk]
    exact ⟨.cons (by change b+1+k.val≤b+1+r; omega) ((forward_step x i b t k hk).symm ▸ hA),hB⟩

private theorem backward_trace {n r : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (f : Bool) (k : Fin (r+1)) :
    let as := List.replicate (r-k.val) (0 : Fin 1)
    BoundedTrace (columnProbe r) x (b+1+r) (probeBackward i b t f k) as ∧
    read (TwoTrack.step (columnProbe r) x) (probeBackward i b t f k) as =
      probeBackward i b t f (Fin.last r) := by
  generalize h : r-k.val=v
  induction v generalizing k with
  | zero =>
    have hk : k=Fin.last r := Fin.ext (by simpa using Nat.le_antisymm (by have := k.isLt; omega) (by omega))
    subst k
    exact ⟨.nil (Nat.sub_le ..),rfl⟩
  | succ v ih =>
    have hk : k.val < r := by omega
    let j : Fin (r+1) := ⟨k.val+1,by omega⟩
    obtain ⟨hA,hB⟩ := ih j (by dsimp [j]; omega)
    simp only [List.replicate_succ,List.replicate_zero,read_cons,backward_step x i b t f k hk]
    exact ⟨.cons (Nat.sub_le ..) ((backward_step x i b t f k hk).symm ▸ hA),hB⟩

theorem column_probe_trace {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b r : ℕ) (t : ℕ→Symbol) :
    let as := List.replicate (2*r+1) (0 : Fin 1)
    BoundedTrace (columnProbe r) x (b+1+r) (probeForward i b t 0) as ∧
    read (TwoTrack.step (columnProbe r) x) (probeForward i b t 0) as =
      probeBackward i b t ((t (b+1+r)).2) (Fin.last r) := by
  obtain ⟨hA,hB⟩ := forward_trace x i b t (0 : Fin (r+1))
  obtain ⟨hC,hD⟩ := backward_trace x i b t ((t (b+1+r)).2) (0 : Fin (r+1))
  simp only [Fin.val_zero,Nat.sub_zero] at hA hB hC hD
  have hL : 2*r+1=r+(r+1) := by omega
  simp only [hL,List.replicate_add,List.replicate_succ,read_append,hB,read_cons,forward_mid]
  refine ⟨hA.append ?_,hD⟩
  rw [hB]
  exact .cons le_rfl (forward_mid x i b t ▸ hC)

theorem compiled_column_probe {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b r : ℕ) (t : ℕ→Symbol) :
    ∃ (as : List (Fin 1)), as.length=4*(2*r+1) ∧
      Within (compile (columnProbe r)) x (2*(b+1+r)+1) (encode (probeForward i b t 0)) as ∧
      read (unboundedStep (compile (columnProbe r)) x) (encode (probeForward i b t 0)) as =
        encode (probeBackward i b t ((t (b+1+r)).2) (Fin.last r)) := by
  obtain ⟨hS,hR⟩ := column_probe_trace x i b r t
  refine ⟨expand (List.replicate (2*r+1) 0),?_,hS.expand,?_⟩
  · rw [Counter.expand_length,List.length_replicate]
  · rw [read_expand,hR]

end P13.Diagnostics.Indexed.PhysicalAdapter
