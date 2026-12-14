import P13.PhysicalCounting.DiagnosticFixedPadding

/-! From a wholly blank tape, count input bits, move onto the left
delimiter, and append a fixed number of high zero rows. This is the
deterministic prefix of the diagnostic initializer, independent of
the table dimensions or input bits. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def diagnosticOrigin : ℕ := 127

def leftOne : Source 2 1 where
  initial := 0
  action p _ v _ := if p=0 then .next 1 v .stay .left else .next 1 v .stay .stay

def leftOneExit (p : Fin 2) : Bool := p=1

theorem left_one_step {n : ℕ} (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) :
    FirstExit leftOne x leftOneExit (bankAt 0 i (b+1) t) [0] (bankAt 1 i b t) ∧
    BoundedTrace leftOne x (b+1) (bankAt 0 i (b+1) t) [0] := by
  have he : TwoTrack.step leftOne x (bankAt 0 i (b+1) t) 0=bankAt 1 i b t := by
    simp [TwoTrack.step,leftOne,bankAt,move,moveNat,Counter.put_same]
  refine ⟨.more rfl ?_,.cons le_rfl ?_⟩ <;> rw [he]
  · exact .done rfl
  · exact .nil (Nat.le_succ _)

def lengthAligned := link (lengthEntryProgram 7) leftOne (lengthEntryExit 7) (fun _ => 0)

def lengthAlignedExit : Fin (EntrySize 7+2)→Bool := secondExit leftOneExit

def blankPadded (k : ℕ) := link lengthAligned (alignedPadding 128 k)
  lengthAlignedExit (fun _ => (alignedPadding 128 k).initial)

def blankPaddedExit (k : ℕ) :
    Fin ((EntrySize 7+2)+((3+paddingControls 128 k)+3))→Bool :=
  secondExit (secondExit sweepExit)

theorem blank_padded_first {n : ℕ} (x : Fin n→Bool) (k : ℕ) (hk : 0<k) :
    let W := Length.width n
    let i := (⟨n+1,by omega⟩ : Fin (n+2))
    let top := 128+128*(W+k)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (ws : List (Row 128)),
      as.length≤4^7*(n*(2*W+4)+3)+129+3+128*W+128*(W+k)+k*(128+2)+6 ∧
      BoundedTrace (blankPadded k) x top (initial (blankPadded k)) as ∧
      FirstExit (blankPadded k) x (blankPaddedExit k) (initial (blankPadded k)) as
        (mapConfig rightPC (mapConfig rightPC (sweepAt 2 i diagnosticOrigin u))) ∧
      ws.length=W+k ∧ u diagnosticOrigin=marker ∧ Rows u 128 ws ∧ u top=marker ∧
      (∀ p : Fin 128,value (column p ws)=if p.val=0 then n else 0) := by
  dsimp only
  let W := Length.width n
  let i : Fin (n+2) := ⟨n+1,by omega⟩
  let b := diagnosticOrigin
  let top := 128+128*(W+k)
  let A := lengthEntryProgram 7
  let ae := lengthEntryExit 7
  let f := fun (_ : Fin (EntrySize 7)) => (0 : Fin 2)
  let B := alignedPadding 128 k
  let g := fun (_ : Fin (EntrySize 7+2)) => B.initial
  obtain ⟨as,t,ws,hCost,hBound,hExit,hL,hRows,hR,hW,hVal⟩ := blank_length_entry_first x 7
  change ws.length=W at hW
  have hCap : RowStride.maxIndex (W+1) 7≤top := by
    have q := RowStride.maxIndex_cells (W+1) 7
    change RowStride.maxIndex (W+1) 7+1=128*(W+1+1) at q
    change _≤128+128*(W+k)
    omega
  obtain ⟨hm,hmB⟩ := left_one_step x i b t
  have hIn : resumeConfig f (mapConfig rightPC (advanceAt (Fin.last (2^7)) i 128 t))=
      bankAt (q:=2) 0 i (b+1) t := rfl
  have hLeft := linked_first_exit A leftOne ae leftOneExit f x (0 : Fin 1) hExit (hIn.symm ▸ hm)
  obtain ⟨hLeftB,_⟩ := hExit.chain_bounded A leftOne ae f x (0 : Fin 1) (hBound.mono hCap)
    (hIn.symm ▸ hmB.mono (by change 128≤top; dsimp [top]; omega))
  obtain ⟨u,bs,hT,hP,hPB,hData,hLeftMark,hRightMark,hAllVal⟩ :=
    fixed_pad_aligned x i b k t ws hL hRows hR
  let out := ws++List.replicate k (fun (_ : Fin 128) => false)
  have hOut : out.length=W+k := by simp [out,hW]
  have hBoundEq : b+1+128*out.length=top := by
    rw [hOut]
    rfl
  change BoundedTrace B x (b+1+128*out.length) (bankAt B.initial i b t) bs at hPB
  change u (b+1+128*out.length)=marker at hRightMark
  change bs.length=128*ws.length+128*out.length+k*(128+2)+6 at hT
  rw [hBoundEq] at hPB hRightMark
  have hOutCfg : resumeConfig g (mapConfig rightPC (bankAt 1 i b t))=
    bankAt B.initial i b t := rfl
  have hFull := linked_first_exit lengthAligned B lengthAlignedExit (secondExit sweepExit)
    g x (0 : Fin 1) hLeft (hOutCfg.symm ▸ hP)
  obtain ⟨hFullB,_⟩ := hLeft.chain_bounded lengthAligned B lengthAlignedExit g x (0 : Fin 1)
    hLeftB (hOutCfg.symm ▸ hPB)
  refine ⟨(as++0::[0])++0::bs,u,out,?_,hFullB,hFull,hOut,hLeftMark,hData,hRightMark,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,hT,hW,hOut]
    change as.length≤4^7*(n*(2*W+4)+3)+1+128 at hCost
    dsimp only [W] at hCost ⊢
    omega
  · intro p
    exact (hAllVal p).trans (hVal p)

end P13.Diagnostics.Indexed.PhysicalAdapter
