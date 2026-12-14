import P13.PhysicalBankReadWrite

namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def writeSourceStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config ReadWriteWidth n :=
  mapConfig leftPC (bankBitSourceStart i b t)

def writeSourceEnd {n : ℕ} (wanted : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config ReadWriteWidth n :=
  mapConfig rightPC (driveStart (patchDriver wanted) 2 i (b+1) t)

def writeExit : Fin ReadWriteWidth→Bool := secondExit (nodeExit (fun p : Fin 3 => decide (p=2)))

theorem bank_read_write_first {n k : ℕ} (input : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 8)) (w : Fin (2^k)) (j : Fin k) (wanted : Bool)
    (hZ : value (column 0 ws)=0) (hI : value (column 1 ws)=j.val)
    (hM : value (column 2 ws)=1) (hQ : value (column 5 ws)=0) (hOne : value (column 6 ws)=1)
    (hCopy : column 3 ws=column 7 ws) (hWord : value (column 7 ws)=w.val)
    (hFit : k≤ws.length) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hr : t (b+1+8*ws.length)=marker) :
    let U := 4*(8*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 8)),
      as.length≤(2*j.val+1)*U+1+(4*(w.val/2^j.val)+2)*U+12+1+U ∧
      BoundedTrace (bankReadWrite wanted) input (b+1+8*ws.length) (writeSourceStart i b t) as ∧
      FirstExit (bankReadWrite wanted) input writeExit (writeSourceStart i b t) as (writeSourceEnd wanted i b u) ∧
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
  obtain ⟨bs,v,hB,hSpace,hRead,hRows',hFrame'⟩ := H.replay b u hl' hRows hr'
  change bs.length≤1*(4*(8*vs.length)+3) at hB
  rw [hLen,Nat.one_mul] at hB
  change BoundedTrace _ _ (b+1+8*vs.length) _ _ at hSpace
  rw [hLen] at hSpace
  have hResume := patch_resume_exact wanted old i b u
  obtain ⟨hTrace,_⟩ := hExit.chain_bounded bankBit (drive (patchDriver wanted)) bankBitExit
    (bitWriteResume wanted) input (0 : Fin 1) hBefore (hResume.symm ▸ hSpace)
  have hExact := linked_first_exit bankBit (drive (patchDriver wanted)) bankBitExit
    (nodeExit (fun p => decide (p=2))) (bitWriteResume wanted) input (0 : Fin 1) hExit (hResume.symm ▸ hRead)
  refine ⟨as++0::bs,v,_,?_,hTrace,hExact,hRows',H.live.width.trans hLen,hV.1,?_⟩
  · rw [List.length_append,List.length_cons]
    calc
      _ = (as.length+1)+bs.length := by omega
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_right hTime 1) hB
  · intro a ha
    exact (hFrame' a (by simpa only [hLen] using ha)).trans (hFrame a ha)

end P13.Diagnostics.Indexed.PhysicalAdapter
