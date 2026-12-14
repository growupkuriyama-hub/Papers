import P13.PhysicalWideHeads
import P13.PhysicalBankBoundary
import P13.PhysicalBankReadWrite
import P13.PackedOrdinalStep

/-! Apply a selected live instruction directly to the mask and flag
returned by the physical observation. The second read of the source
word is unnecessary. Shared bank boundaries and caller columns are
preserved on successful and failed head moves. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev PatchWidth := 3*Wide.size 8
abbrev ObservedTailSize (C : ℕ) := 2+WideHeadWidth C
abbrev ObservedUpdateSize (C : ℕ) := PatchWidth+ObservedTailSize C

def patchStop (p : Fin 3) : Bool := p=2

def observedTail {C : ℕ} (sel : Fin 6↪Fin C) (di dj : Direction) : Source (ObservedTailSize C) 1 :=
  link enterNextBank (wideCheckedHeads sel di dj) nextBankExit
    (fun _ => (wideCheckedHeads sel di dj).initial)

def observedUpdate {C : ℕ} (sel : Fin 6↪Fin C) (v : Bool) (di dj : Direction) :
    Source (ObservedUpdateSize C) 1 :=
  link (drive (patchDriver v)) (observedTail sel di dj) (nodeExit patchStop)
    (fun _ => (observedTail sel di dj).initial)

def observedUpdateExit {C : ℕ} : Fin (ObservedUpdateSize C)→Bool :=
  secondExit (secondExit wideHeadsExit)

def observedUpdateStart {C n : ℕ} (v old : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config (ObservedUpdateSize C) n :=
  mapConfig leftPC (driveStart (patchDriver v) (oldPC old) i (b+1) t)

def observedUpdateEnd {C n ni nj : ℕ} (sel : Fin 6↪Fin C) (di dj : Direction) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (I : Fin ni) (J : Fin nj) : Config (ObservedUpdateSize C) n :=
  mapConfig rightPC (mapConfig rightPC (wideHeadOutcome sel di dj i b t I J))

theorem update_start_pc {C n : ℕ} (v old : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    observedUpdateStart (C:=C) v old i b t=some (some (leftPC (patchEntry v old),i,b+1,t)) := by
  rfl

theorem observed_update_first {C n k : ℕ} (sel : Fin 6↪Fin C) (x : Fin n→Bool)
    (i I : Fin (n+2)) (J : Fin (k+1)) (v : Bool) (di dj : Direction) (word : Fin (2^(k+1)))
    (b : ℕ) (t : ℕ→Symbol) (data : List (Row 8)) (heads : List (Row C))
    (hMask : value (column 2 data)=2^J.val) (hWord : value (column 7 data)=word.val) (hFit : k+1≤data.length)
    (hOne : value (column (sel 0) heads)=1) (hI : value (column (sel 1) heads)=I.val)
    (hNi : value (column (sel 2) heads)=n+2) (hJ : value (column (sel 3) heads)=J.val)
    (hNj : value (column (sel 4) heads)=k+1)
    (hl : t b=marker) (hd : Rows t (b+1) data) (hm : t (b+1+8*data.length)=marker)
    (hh : Rows t (b+1+8*data.length+1) heads) (hr : t (b+1+8*data.length+1+C*heads.length)=marker) :
    let old := word.val.testBit J.val
    let mid := b+1+8*data.length
    let cap := mid+1+C*heads.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (outData : List (Row 8)) (outHeads : List (Row C)),
      as.length≤(4*(8*data.length)+3)+1+(8*data.length+1)+1+(6*(4*(C*heads.length)+3)+1) ∧
      BoundedTrace (observedUpdate sel v di dj) x cap (observedUpdateStart v old i b t) as ∧
      FirstExit (observedUpdate sel v di dj) x observedUpdateExit (observedUpdateStart v old i b t) as
        (observedUpdateEnd sel di dj i mid u I J) ∧
      Rows u (b+1) outData ∧ outData.length=data.length ∧
      value (column 7 outData)=(packedWrite word J v).val ∧
      Rows u (mid+1) outHeads ∧ outHeads.length=heads.length ∧
      (∀ I',move di I=some I'→value (column (sel 1) outHeads)=I'.val) ∧
      (match move di I with
        | none => column (sel 3) outHeads=column (sel 3) heads
        | some _ => ∀ J',move dj J=some J'→value (column (sel 3) outHeads)=J'.val) ∧
      (∀ p,p≠sel 1 → p≠sel 3 → p≠sel 5 → column p outHeads=column p heads) := by
  let old := word.val.testBit J.val
  let mid := b+1+8*data.length
  let cap := mid+1+C*heads.length
  let hPatch := patch_until x i data v old
  obtain ⟨as,t₁,hA,hSA,hEA,hData,hFrame⟩ := hPatch.replay b t hl hd hm
  change (∀ p,p≤b ∨ b+8*data.length<p → t₁ p=t p) at hFrame
  let outData := ((bitPatch (2 : Fin 8) 7 old v).effect data).2
  have hLen : outData.length=data.length := hPatch.live.width
  have hValue : value (column 7 outData)=(packedWrite word J v).val :=
    (bitPatch_value (2 : Fin 8) 7 data word J v hFit hWord hMask).1
  have hA' : as.length≤4*(8*data.length)+3 := by simpa using hA
  have hMid : t₁ mid=marker := (hFrame mid (.inr (by change b+8*data.length<b+1+8*data.length; omega))).trans hm
  have hEnd : t₁ cap=marker := (hFrame cap (.inr (by dsimp [cap,mid]; omega))).trans hr
  have hHeads : Rows t₁ (mid+1) heads := hh.congr (fun p hp _ =>
    hFrame p (.inr (by change b+1+8*data.length+1≤p at hp; omega)))
  obtain ⟨hCross,hCS⟩ := enter_bank_trace x i (b+1) (8*data.length) t₁
    (fun p hp hP => by
      obtain ⟨u,hU⟩ := rows_payload hData p hp (by change p<b+1+8*outData.length; rw [hLen]; exact hP)
      rw [hU]; rfl) hMid
  obtain ⟨bs,u,outHeads,hB,hHS,hHE,hRows,hL,hIV,hJV,hKeep,hHFrame⟩ :=
    wide_checked_heads_trace sel di dj x i mid t₁ heads I J hOne hI hNi hJ hNj hMid hHeads hEnd
  let resume₁ := fun (_ : Fin 2) => (wideCheckedHeads sel di dj).initial
  have hR₁ : resumeConfig resume₁ (bankCursor 1 i (mid+1) t₁)=wideHeadsStart sel di i mid t₁ := rfl
  obtain ⟨hTail,_⟩ := hCross.chain_bounded enterNextBank (wideCheckedHeads sel di dj) nextBankExit
    resume₁ x (0 : Fin 1) (hCS.mono (l:=cap) (by dsimp [cap,mid]; omega)) (hR₁.symm ▸ hHS)
  have hTailE := linked_first_exit enterNextBank (wideCheckedHeads sel di dj) nextBankExit
    wideHeadsExit resume₁ x (0 : Fin 1) hCross (hR₁.symm ▸ hHE)
  let resume₂ := fun (_ : Fin PatchWidth) => (observedTail sel di dj).initial
  have hR₂ : resumeConfig resume₂ (driveStart (patchDriver v) 2 i (b+1) t₁)=
      mapConfig leftPC (bankCursor 0 i (b+1) t₁) := rfl
  obtain ⟨hAll,_⟩ := hEA.chain_bounded (drive (patchDriver v)) (observedTail sel di dj) (nodeExit patchStop)
    resume₂ x (0 : Fin 1) (hSA.mono (l:=cap) (by change b+1+8*data.length≤cap; dsimp [cap,mid]; omega))
    (hR₂.symm ▸ hTail)
  have hAllE := linked_first_exit (drive (patchDriver v)) (observedTail sel di dj) (nodeExit patchStop)
    (secondExit wideHeadsExit) resume₂ x (0 : Fin 1) hEA (hR₂.symm ▸ hTailE)
  have hData' : Rows u (b+1) outData := hData.congr (fun p _ hp =>
    hHFrame p (.inl (by rw [hLen] at hp; dsimp [mid]; omega)))
  refine ⟨as++0::(List.replicate (8*data.length+1) 0++0::bs),u,outData,outHeads,?_,hAll,hAllE,
    hData',hLen,hValue,hRows,hL,hIV,?_,hKeep⟩
  · rw [List.length_append,List.length_cons,List.length_append,List.length_replicate,List.length_cons]
    omega
  · cases hm : move di I <;> simpa only [hm] using hJV

end P13.Diagnostics.Indexed.PhysicalAdapter
