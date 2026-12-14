import P13.PhysicalBankBitExit
import P13.PhysicalTableRead.TwoTrackPackedWriteCommand

/-! A single physical routine reads the addressed work bit and
then patches it. Both the mask and the old-bit control flag
are actual outputs of the preceding subroutine. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def oldPC (old : Bool) : Fin 3 := if old then 1 else 0

def patchDriver (wanted : Bool) : Driver 8 3 1 where
  entry := 0
  cmd p := bitPatch 2 7 (decide (p=1)) wanted
  branch p _ _ _ := if p=2 then .accept else .next 2 .stay

def patchEntry (wanted old : Bool) : Fin (3*Wide.size 8) :=
  drivePC (oldPC old) (((patchDriver wanted).cmd (oldPC old)).macro (c:=1)).initial

def bitWriteResume (wanted : Bool) (p : Fin (bitMathWidth+ProbeWidth 5)) : Fin (3*Wide.size 8) :=
  patchEntry wanted (bankBitFlag p)

abbrev ReadWriteWidth := (bitMathWidth+ProbeWidth 5)+(3*Wide.size 8)

def bankReadWrite (wanted : Bool) : Source ReadWriteWidth 1 :=
  link bankBit (drive (patchDriver wanted)) bankBitExit (bitWriteResume wanted)

def readWriteStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize ReadWriteWidth) n :=
  encode (mapConfig leftPC (bankBitSourceStart i b t))

def readWriteEnd {n : ℕ} (wanted : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    UnboundedState (controlSize ReadWriteWidth) n :=
  encode (mapConfig rightPC (driveStart (patchDriver wanted) 2 i (b+1) t))

theorem patch_resume_exact {n : ℕ} (wanted old : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (bitWriteResume wanted) (bankBitSourceEnd i b t old)=
      driveStart (patchDriver wanted) (oldPC old) i (b+1) t := by
  have hb : b+1+5-5=b+1 := by omega
  simp [resumeConfig,bankBitSourceEnd,probeBackward,mapConfig,bitWriteResume,bankBitFlag,rightPC,
    probeFlag_back,patchEntry,driveStart,Command.macro,Wide.program,Wide.active,hb]
  exact hb

theorem patch_until {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2)) (ws : List (Row 8)) (wanted old : Bool) :
    Until (patchDriver wanted) input (fun p => decide (p=2)) ⟨oldPC old,i,ws⟩ [0]
      ⟨2,i,((bitPatch (2 : Fin 8) 7 old wanted).effect ws).2⟩ := by
  have hNext : nextLive (patchDriver wanted) input ⟨oldPC old,i,ws⟩ 0 =
      some ⟨2,i,((bitPatch (2 : Fin 8) 7 old wanted).effect ws).2⟩ := by
    cases old <;> simp [nextLive,patchDriver,oldPC,move]
  have hGo : (decide (oldPC old=2) : Bool)=false := by cases old <;> decide
  exact .more hGo hNext (.done rfl)

private theorem read_from_first {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {exit : Fin q→Bool} {p u : Config q n} {as : List (Fin c)} (h : FirstExit M x exit p as u) :
    read (TwoTrack.step M x) p as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem compiled_bank_read_write {n k : ℕ} (input : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 8)) (w : Fin (2^k)) (j : Fin k) (wanted : Bool)
    (hZ : value (column 0 ws)=0) (hI : value (column 1 ws)=j.val)
    (hM : value (column 2 ws)=1) (hQ : value (column 5 ws)=0) (hOne : value (column 6 ws)=1)
    (hCopy : column 3 ws=column 7 ws) (hWord : value (column 7 ws)=w.val)
    (hFit : k≤ws.length) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hr : t (b+1+8*ws.length)=marker) :
    let U := 4*(8*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 8)),
      as.length≤4*((2*j.val+1)*U+1+(4*(w.val/2^j.val)+2)*U+12+1+U) ∧
      Within (compile (bankReadWrite wanted)) input (2*(b+1+8*ws.length)+1) (readWriteStart i b t) as ∧
      read (unboundedStep (compile (bankReadWrite wanted)) input) (readWriteStart i b t) as =
        readWriteEnd wanted i b u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 7 out)=(packedWrite w j wanted).val ∧
      (∀ a,a≤b ∨ b+8*ws.length<a → u a=t a) := by
  let old := w.val.testBit j.val
  obtain ⟨as,u,vs,hTime,hBefore,hExit,hRows,hLen,hMask,_,_,hKeep,hFrame⟩ :=
    bank_bit_first input i b t ws j.val hZ hI hM hQ hOne hCopy
      (j.isLt.trans_le hFit) hl hw hr
  rw [hWord] at hTime hExit
  have hl' : u b=marker := (hFrame b (.inl le_rfl)).trans hl
  have hr' : u (b+1+8*vs.length)=marker := by rw [hLen,hFrame _ (.inr (by omega)),hr]
  have hBound : k≤vs.length := hLen.symm ▸ hFit
  have hWord' : value (column 7 vs)=w.val := (congrArg value hKeep).trans hWord
  have hV := bitPatch_value (2 : Fin 8) 7 vs w j wanted hBound hWord' hMask
  let H := patch_until input i vs wanted old
  obtain ⟨bs,v,hB,hSpace,hRead,hRows',hFrame'⟩ := H.live.replay b u hl' hRows hr'
  change bs.length≤1*(4*(8*vs.length)+3) at hB
  rw [hLen,Nat.one_mul] at hB
  change BoundedTrace _ _ (b+1+8*vs.length) _ _ at hSpace
  rw [hLen] at hSpace
  have hResume := patch_resume_exact wanted old i b u
  obtain ⟨hTrace,hRead'⟩ := hExit.chain_bounded bankBit (drive (patchDriver wanted)) bankBitExit
    (bitWriteResume wanted) input (0 : Fin 1) hBefore (hResume.symm ▸ hSpace)
  rw [hResume,hRead] at hRead'
  refine ⟨expand (as++0::bs),v,_,?_,hTrace.expand,?_,hRows',H.live.width.trans hLen,hV.1,?_⟩
  · rw [Counter.expand_length,List.length_append,List.length_cons]
    calc
      _ = 4*((as.length+1)+bs.length) := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hTime 1) hB)
  · exact (read_expand _ _ _ _).trans (congrArg encode hRead')
  · intro a ha
    exact (hFrame' a (by simpa only [hLen] using ha)).trans (hFrame a ha)

end P13.Diagnostics.Indexed.PhysicalAdapter
