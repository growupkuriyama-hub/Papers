import P13.PhysicalBitWriter
import P13.PhysicalTableRead.TwoTrackPackedWriteCommand
import P13.PhysicalSerial

/-! Read and replace one addressed bit of a packed work register in
a wider caller bank. The read computes its own mask and the old bit
selects the physical patch. All digits outside the selected eight
columns are preserved. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def widePatchDriver {C : ℕ} (sel : Fin 8↪Fin C) (wanted : Bool) : Driver C 3 1 where
  entry := 0
  cmd p := bitPatch (sel 2) (sel 7) (decide (p=1)) wanted
  branch p _ _ _ := if p=2 then .accept else .next 2 .stay

def widePatchStop (p : Fin 3) : Bool := decide (p=2)

def widePatchResume {C : ℕ} (sel : Fin 8↪Fin C) (wanted : Bool) (p : Fin (WideBitSize sel)) :
    Fin (3*Wide.size C) :=
  let a := bitForWritePC (bitForWrite sel p)
  drivePC a (((widePatchDriver sel wanted).cmd a).macro (c:=1)).initial

def wideWorkPatch {C : ℕ} (sel : Fin 8↪Fin C) (wanted : Bool) : AlignedRoutine :=
  ⟨WideBitSize sel+3*Wide.size C,
    link (wideBit sel) (drive (widePatchDriver sel wanted)) (wideBitExit sel) (widePatchResume sel wanted),
    secondExit (nodeExit widePatchStop)⟩

private theorem wide_patch_resume {C N : ℕ} (sel : Fin 8↪Fin C) (wanted old : Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (widePatchResume sel wanted) (wideBitEnd sel i b t old) =
      driveStart (widePatchDriver sel wanted) (bitForWritePC old) i (b+1) t := by
  cases old <;> simp [wideBitEnd,probeBackward,bitForWritePC,bitForWrite,probeFlag_back,
    resumeConfig,mapConfig,rightPC,widePatchResume,driveStart,Command.macro,Wide.program,Wide.active]

private theorem wide_patch_until {C N : ℕ} (sel : Fin 8↪Fin C)
    (x : Fin N→Bool) (i : Fin (N+2)) (ws : List (Row C)) (wanted old : Bool) :
    Until (widePatchDriver sel wanted) x widePatchStop ⟨bitForWritePC old,i,ws⟩ [0]
      ⟨2,i,((bitPatch (sel 2) (sel 7) old wanted).effect ws).2⟩ := by
  have hNext : nextLive (widePatchDriver sel wanted) x ⟨bitForWritePC old,i,ws⟩ 0 =
      some ⟨2,i,((bitPatch (sel 2) (sel 7) old wanted).effect ws).2⟩ := by
    cases old <;> simp [nextLive,widePatchDriver,bitForWritePC,move]
  have hGo : widePatchStop (bitForWritePC old)=false := by cases old <;> decide
  exact .more hGo hNext (.done rfl)

theorem wide_work_patch_first {C N k : ℕ} (sel : Fin 8↪Fin C) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (word : Fin (2^k)) (j : Fin k) (wanted : Bool)
    (hZ : value (column (sel 0) ws)=0) (hI : value (column (sel 1) ws)=j.val)
    (hM : value (column (sel 2) ws)=1) (hQ : value (column (sel 5) ws)=0)
    (hOne : value (column (sel 6) ws)=1) (hCopy : column (sel 3) ws=column (sel 7) ws)
    (hWord : value (column (sel 7) ws)=word.val) (hFit : k≤ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    ∃ u out debit, AlignedRun (wideWorkPatch sel wanted) x i (b+1) (b+1+C*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      value (column (sel 7) out)=(packedWrite word j wanted).val ∧
      ∀ p,p∉Set.range sel→column p out=column p ws := by
  let old := word.val.testBit j.val
  let D := widePatchDriver sel wanted
  obtain ⟨as,tA,a,hTimeA,hSpaceA,hExitA,hDataA,hLenA,hMask,hStored,hKeepA,hFrameA⟩ :=
    wide_bit_first sel x i b t ws j.val hZ hI hM hQ hOne hCopy (j.isLt.trans_le hFit) hL hRows hR
  change FirstExit (wideBit sel) x (wideBitExit sel) (wideBitStart sel i b t) as
    (wideBitEnd sel i b tA ((value (column (sel 7) ws)).testBit j.val)) at hExitA
  rw [hWord] at hExitA
  have hLA := (hFrameA _ (.inl le_rfl)).trans hL
  have hRA : tA (b+1+C*a.length)=marker := by
    rw [hLenA,hFrameA _ (.inr (by omega)),hR]
  have hValue := bitPatch_value (sel 2) (sel 7) a word j wanted (by rwa [hLenA])
    ((congrArg value hStored).trans hWord) hMask
  let H := wide_patch_until sel x i a wanted old
  obtain ⟨cs,u,_,hSpaceB,hExitB,hData,hFrameB⟩ := H.replay b tA hLA hDataA hRA
  change BoundedTrace _ x (b+1+C*a.length) _ _ at hSpaceB
  change (∀ p,p≤b ∨ b+C*a.length<p → u p=tA p) at hFrameB
  rw [hLenA] at hSpaceB hFrameB
  have hResume := wide_patch_resume sel wanted old i b tA
  have hAll := linked_first_exit (wideBit sel) (drive D) (wideBitExit sel) (nodeExit widePatchStop)
    (widePatchResume sel wanted) x (0 : Fin 1) hExitA (hResume.symm ▸ hExitB)
  obtain ⟨hSpace,_⟩ := hExitA.chain_bounded (wideBit sel) (drive D) (wideBitExit sel)
    (widePatchResume sel wanted) x (0 : Fin 1) hSpaceA (hResume.symm ▸ hSpaceB)
  let pc := drivePC (2 : Fin 3) ((D.cmd 2).macro (c:=1)).initial
  exact ⟨u,_,(as++0::cs).length,⟨⟨rightPC pc,as++0::cs,le_rfl,hSpace,hAll⟩⟩,
    hData,H.live.width.trans hLenA,(hFrameB _ (.inl le_rfl)).trans hLA,
    (hFrameB _ (.inr (by omega))).trans ((hFrameA _ (.inr (by omega))).trans hR),
    hValue.1,fun p hp => (hValue.2 p (fun e => hp ⟨7,e.symm⟩)).trans (hKeepA p hp)⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
