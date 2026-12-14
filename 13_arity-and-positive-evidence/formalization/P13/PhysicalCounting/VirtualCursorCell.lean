import P13.PhysicalCounting.VirtualInputSpec
import P13.PhysicalCounting.AlignedBankPhase
import P13.PhysicalCounting.SameTapeGuardCall
import P13.PhysicalPreparedQuery

/-! The cursor step is actual finite control on a delimited two-track
bank. A silent source instruction does nothing. A Boolean emission
compares the current ordinal with the requested address, saves the
bit on equality, and increments the counter exactly once. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

/-- The physical latch stores only the Boolean payload. For a legal
interior address the count guarantees that the bit was seen. -/
structure CursorColumns where
  target : Fin 128
  count : Fin 128
  latch : Fin 128
  one : Fin 128
  fixed : latch≠initZero
  distinct : count≠latch

def CursorColumns.Reads (L : CursorColumns) (v : BankNumbers) (target : ℕ) (s : Cursor) : Prop :=
  v L.target=target ∧ v L.count=s.count ∧ v L.latch=(s.hit.getD false).toNat

def cursorCapture (L : CursorColumns) (f : Bool) : AlignedRoutine :=
  let plan := [(L.count,L.target,true)]
  let src := if f then L.one else initZero
  conditionalCall initZero plan (copyRoutine initZero [(src,L.latch)]) .skip

def cursorAction (L : CursorColumns) : Option Bool→AlignedRoutine
  | none => .skip
  | some f => (cursorCapture L f).thenCall (alignedBankPhase (offsetPhase .add L.count))

private theorem capture_first {N : ℕ} (L : CursorColumns) (f : Bool)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row 128)) (hZero : bankNumbers ws initZero=0) (hOne : bankNumbers ws L.one=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out d, AlignedRun (cursorCapture L f) x i (b+1) (b+1+128*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out L.latch =
        (if bankNumbers ws L.target=bankNumbers ws L.count then f.toNat else bankNumbers ws L.latch) ∧
      ∀ j,j≠L.latch → bankNumbers out j=bankNumbers ws j := by
  let plan : List (RegisterTest 128) := [(L.count,L.target,true)]
  let src := if f then L.one else initZero
  let copy : List (Fin 128×Fin 128) := [(src,L.latch)]
  have hCmp : plan.all (registerTest ws)=decide (bankNumbers ws L.target=bankNumbers ws L.count) := by
    simp [plan,registerTest,bankNumbers,eq_comm]
  by_cases h : bankNumbers ws L.target=bankNumbers ws L.count
  · obtain ⟨u,hRun,hData,hLeft,hRight⟩ := copy_routine_first initZero copy x i b t ws hL hRows hR
    have hSel : AlignedRun (selectedRoutine (copyRoutine initZero copy) .skip (plan.all (registerTest ws)))
        x i (b+1) (b+1+128*ws.length) (copy.length*(4*(128*ws.length)+3)) t u := by
      rw [hCmp,decide_eq_true h]
      exact hRun
    refine ⟨u,runCopies copy ws,_,conditional_call_same_tape initZero plan _ _ x i b t u ws hL hRows hR hSel,
      hData,runCopies_length _ _,hLeft,hRight,?_,?_⟩
    · rw [if_pos h,bankNumbers,runCopies_column]
      simp only [copy,copyOrigin,if_pos rfl]
      change bankNumbers ws src=f.toNat
      cases f <;> simp [src,hZero,hOne]
    · intro j hj
      simp [bankNumbers,runCopies_column,copyOrigin,copy,hj]
  · have hSel : AlignedRun (selectedRoutine (copyRoutine initZero copy) .skip (plan.all (registerTest ws)))
        x i (b+1) (b+1+128*ws.length) 0 t t := by
      rw [hCmp,decide_eq_false h]
      exact aligned_skip _ _ _ _ (by omega) _
    exact ⟨t,ws,_,conditional_call_same_tape initZero plan _ _ x i b t t ws hL hRows hR hSel,
      hRows,rfl,hL,hR,(if_neg h).symm,fun _ _ => rfl⟩

theorem cursor_action_first {N : ℕ} (L : CursorColumns) (a : Option Bool)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (target : ℕ) (s : Cursor) (hBank : L.Reads (bankNumbers ws) target s)
    (hTarget : L.target≠L.latch ∧ L.target≠L.count)
    (hFit : (s.observe target a).count<2^ws.length)
    (hZero : bankNumbers ws initZero=0) (hOne : bankNumbers ws L.one=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out d, AlignedRun (cursorAction L a) x i (b+1) (b+1+128*ws.length) d t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      L.Reads (bankNumbers out) target (s.observe target a) ∧
      ∀ j,j≠L.latch → j≠L.count → bankNumbers out j=bankNumbers ws j := by
  cases a with
  | none => exact ⟨t,ws,0,aligned_skip _ _ _ _ (by omega) _,hRows,rfl,hL,hR,hBank,fun _ _ _ => rfl⟩
  | some f =>
    obtain ⟨ta,w,da,hA,hWa,hLa,hMa,hRa,hLatch,hKeep⟩ :=
      capture_first L f x i b t ws hZero hOne hL hRows hR
    have hFit' : bankNumbers w L.count+1<2^w.length := by
      rw [hKeep _ L.distinct,hBank.2.1,hLa]
      exact hFit
    have hz : bankNumbers w initZero=0 := (hKeep _ L.fixed.symm).trans hZero
    obtain ⟨u,out,d,hB,hw,hLen,hLeft,hRight,hNums⟩ :=
      aligned_bank_phase_first (B:=offsetPhase .add L.count)
        (P:=fun W v => v initZero=0 ∧ v L.count+1<2^W)
        (F:=fun v => Function.update v L.count (v L.count+1))
        (increment_phase L.count) x i b ta w hMa hWa (by rwa [hLa]) ⟨hz,hFit'⟩
    rw [hLa] at hB hRight
    refine ⟨u,out,_,hA.then hB,hw,hLen.trans hLa,hLeft,hRight,?_,?_⟩
    · refine ⟨?_,?_,?_⟩
      · rw [hNums,Function.update_of_ne hTarget.2,hKeep _ hTarget.1,hBank.1]
      · rw [hNums,Function.update_self,hKeep _ L.distinct,hBank.2.1]
        rfl
      · rw [hNums,Function.update_of_ne L.distinct.symm,hLatch,hBank.1,hBank.2.1,hBank.2.2]
        by_cases h : target=s.count <;> simp [Cursor.observe,h]
    · intro j hl hc
      rw [hNums,Function.update_of_ne hc,hKeep _ hl]

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
