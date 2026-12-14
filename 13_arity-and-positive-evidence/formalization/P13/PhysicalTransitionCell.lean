import P13.PhysicalInputBlock
import P13.PhysicalBankEmbedding
import P13.TransitionTapeRows

/-! A dense transition-table cell is one actual consecutive
input block. Once its start has been sought, one physical scan
constructs its numeric state, preserving the other bank columns. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem transition_address_value {n m w : ℕ} (p : Fin n) (a : Fin m) (b : Fin w) :
    (address p a b).val=(p.val*m+a.val)*w+b.val := by
  change b.val+w*a.val+(m*w)*p.val=_
  ring

theorem transition_cell_end {n m w : ℕ} (p : Fin n) (a : Fin m) :
    (p.val*m+a.val)*w+w≤n*(m*w) := by
  by_cases hw : w=0
  · simp [hw]
  · let j : Fin w := ⟨w-1,by omega⟩
    have hj := (address p a j).isLt
    rw [transition_address_value] at hj
    dsimp [j] at hj
    omega

theorem transition_cell_block {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n)
    (p : Fin n) (a : Fin m) :
    inputBlock (raw h d) ((p.val*m+a.val)*w) w=(d p a).val := by
  apply input_block_numeric _ _ _ _ ((d p a).isLt.trans_le h)
  intro j hj
  let b : Fin w := ⟨j,hj⟩
  have he : (address p a b).val=(p.val*m+a.val)*w+j := transition_address_value p a b
  rw [←he]
  simp only [streamBit,dif_pos (address p a b).isLt,Fin.eta]
  exact raw_address h d p a b

structure DensePrefix {N n m : ℕ} (x : Fin N→Bool) (w : ℕ) (d : Fin n→Fin m→Fin n) : Prop where
  size : n*(m*w)≤N
  bit : ∀ (p : Fin n) (a : Fin m) (j : Fin w), streamBit x ((p.val*m+a.val)*w+j.val)=(d p a).val.testBit j.val

theorem DensePrefix.cell {N n m w : ℕ} {x : Fin N→Bool} {d : Fin n→Fin m→Fin n}
    (e : DensePrefix x w d) (h : n≤2^w) (p : Fin n) (a : Fin m) :
    inputBlock x ((p.val*m+a.val)*w) w=(d p a).val :=
  input_block_numeric _ _ _ _ ((d p a).isLt.trans_le h) (fun j hj => e.bit p a ⟨j,hj⟩)

theorem raw_dense_prefix {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n) :
    DensePrefix (raw h d) w d := by
  refine ⟨le_rfl,?_⟩
  intro p a j
  rw [←transition_address_value p a j]
  simp only [streamBit,dif_pos (address p a j).isLt,Fin.eta]
  exact raw_address h d p a j

/-- A literal block always fits its advertised width, even when
it is not an in-range table entry. -/
theorem input_block_fits_width {N : ℕ} (x : Fin N→Bool) (pos w : ℕ) :
    inputBlock x pos w<2^w := by
  induction w generalizing pos with
  | zero => simp [inputBlock]
  | succ w ih =>
    rw [inputBlock,Nat.pow_succ]
    have h := ih (pos+1)
    cases streamBit x pos <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem numeric_prefix_cell_first {C N n m w : ℕ} (sel : Fin 4↪Fin C)
    (x : Fin N→Bool) (hSize : n*(m*w)≤N) (p : Fin n) (a : Fin m)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hPos : i.val=(p.val*m+a.val)*w+1)
    (hZero : value (column (sel 0) ws)=0)
    (hCount : value (column (sel 1) ws)=w)
    (hOne : value (column (sel 2) ws)=1)
    (hAcc : value (column (sel 3) ws)=0) (hFit : w<ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := liftDriver sel blockDriver
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤(3*w+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit blockDone) (driveStart D 0 i (b+1) t) as
        (driveStart D 3 j (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 3) out)=inputBlock x ((p.val*m+a.val)*w) w ∧
      (∀ r,r∉Set.range sel→column r out=column r ws) ∧
      column (sel 0) out=column (sel 0) ws ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker ∧ j.val=(p.val*m+a.val)*w+w+1 := by
  let small := smallRows sel ws
  have hW : 2^w<2^small.length := by
    rw [smallRows_length]
    exact Nat.pow_lt_pow_right (by decide) hFit
  obtain ⟨as,out,j,hT,hR,hValue,hJ⟩ := block_until x ((p.val*m+a.val)*w) w i
    small 1 0 hPos ((transition_cell_end p a).trans hSize)
    (by simpa only [small,select_column] using hZero) (by simpa only [small,select_column] using hCount)
    (by simpa only [small,select_column] using hOne) (by simpa only [small,select_column] using hAcc)
    (by simpa using hW)
    (by simpa only [Nat.one_mul,Nat.zero_add] using (input_block_fits_width x ((p.val*m+a.val)*w) w).trans hW)
  obtain ⟨v,hRun,hProj,hKeep⟩ :=
    lift_until sel blockDriver x blockDone hR ⟨0,i,ws⟩ rfl
  cases v with
  | mk pc pos rows =>
    have hp : pc=3 := congrArg Snapshot.pc hProj
    have hj : pos=j := congrArg Snapshot.inputHead hProj
    have hProj' : smallRows sel rows=out := congrArg Snapshot.rows hProj
    subst pc
    subst pos
    have hSaved0 := block_preserves_zero hR.live
    change column 0 out=column 0 small at hSaved0
    rw [←hProj'] at hSaved0
    simp only [small,select_column] at hSaved0
    rw [←hProj',select_column,Nat.one_mul,Nat.zero_add] at hValue
    obtain ⟨bs,u,hB,hS,hE,hOut,hFrame⟩ := hRun.replay b t hl hw hr
    change (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) at hFrame
    exact ⟨bs,u,rows,j,hB.trans (Nat.mul_le_mul_right _ hT),hS,hE,hOut,hRun.live.width,hValue,hKeep,hSaved0,
      (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr,hJ⟩

theorem dense_prefix_cell_first {C N n m w : ℕ} (sel : Fin 4↪Fin C)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (e : DensePrefix x w d) (p : Fin n) (a : Fin m)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hPos : i.val=(p.val*m+a.val)*w+1)
    (hZero : value (column (sel 0) ws)=0)
    (hCount : value (column (sel 1) ws)=w)
    (hOne : value (column (sel 2) ws)=1)
    (hAcc : value (column (sel 3) ws)=0) (hFit : w<ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := liftDriver sel blockDriver
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (N+2)),
      as.length≤(3*w+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit blockDone) (driveStart D 0 i (b+1) t) as
        (driveStart D 3 j (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 3) out)=(d p a).val ∧
      (∀ r,r∉Set.range sel→column r out=column r ws) ∧
      column (sel 0) out=column (sel 0) ws ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker ∧ j.val=(p.val*m+a.val)*w+w+1 := by
  rw [←e.cell h p a]
  exact numeric_prefix_cell_first sel x e.size p a i b t ws hPos hZero hCount hOne hAcc hFit hl hw hr

theorem transition_cell_physical_first {C n m w : ℕ} (sel : Fin 4↪Fin C)
    (h : n≤2^w) (d : Fin n→Fin m→Fin n) (p : Fin n) (a : Fin m)
    (i : Fin (n*(m*w)+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hPos : i.val=(p.val*m+a.val)*w+1)
    (hZero : value (column (sel 0) ws)=0)
    (hCount : value (column (sel 1) ws)=w)
    (hOne : value (column (sel 2) ws)=1)
    (hAcc : value (column (sel 3) ws)=0) (hFit : w<ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := liftDriver sel blockDriver
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)) (j : Fin (n*(m*w)+2)),
      as.length≤(3*w+1)*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) (raw h d) (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) (raw h d) (nodeExit blockDone) (driveStart D 0 i (b+1) t) as
        (driveStart D 3 j (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ value (column (sel 3) out)=(d p a).val ∧
      (∀ r,r∉Set.range sel→column r out=column r ws) ∧
      column (sel 0) out=column (sel 0) ws ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker ∧ j.val=(p.val*m+a.val)*w+w+1 := by
  exact dense_prefix_cell_first sel h d (raw h d) (raw_dense_prefix h d) p a i b t ws
    hPos hZero hCount hOne hAcc hFit hl hw hr

end P13.Diagnostics.Indexed.PhysicalAdapter
